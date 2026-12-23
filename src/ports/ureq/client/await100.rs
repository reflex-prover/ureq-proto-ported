use vstd::prelude::*;
use crate::protocol::Http1::fields::Bytes;
use crate::protocol::Http1::Event;
use crate::protocol::Http1::framing::Head;

use crate::ports::ureq::body::BodyWriter;
use crate::ports::ureq::close_reason::CloseReason;
use crate::ports::ureq::coupling::Journal;
use crate::ports::ureq::error::Error;
use crate::ports::ureq::http::StatusCode;
use crate::ports::ureq::parser::{grammar, try_parse_partial_response, try_parse_response, HeadParser};

use super::state::{Await100, RecvResponse, SendBody};
use super::{Await100Result, BodyState, Call, Inner};

verus! {

broadcast use crate::ports::ureq::coupling::lemma_grows_self;

const MAX_AWAIT_100_RESPONSE_HEADERS: usize = 32;

impl Call<Await100> {
    /// Attempt to read a 100-continue response.
    // The caller asks only while `can_keep_await_100` (host-contract.md).
    // [port, T6] [port, T11]
    pub fn try_read_100<H: HeadParser>(&mut self, host: &H, input: &[u8]) -> (r: Result<usize, Error>)
        requires
            old(self).inner.awaiting(), old(self).inner.await_100_continue,
            old(self).inner.journal.grammar() == grammar(host),
        ensures
            self.inner.awaiting(), self.inner.journal.grammar() == grammar(host),
            self.inner == (Inner {
                await_100_continue: self.inner.await_100_continue, close_reason: self.inner.close_reason, journal: self.inner.journal,
                state: BodyState { writer: self.inner.state.writer, ..old(self).inner.state }, ..old(self).inner
            }),
            // only a refusal gives up the body and the connection
            !(r matches Ok(n) && n == 0 && !self.inner.await_100_continue) ==>
                self.inner == (Inner { await_100_continue: self.inner.await_100_continue, journal: self.inner.journal, ..old(self).inner }),
            r matches Ok(n) ==> n <= input@.len() && if n > 0 {
                exists|h: Head| #[trigger] self.inner.journal.did(old(self).inner.journal, Event::Interim(input@.take(n as int), h))
                    && self.inner.await_100_continue == (h.status != 100)
            } else {
                self.inner.journal.kept(old(self).inner.journal) && self.inner.await_100_continue || self.inner.journal.refused(old(self).inner.journal, input@) && !self.inner.await_100_continue
                    && self.inner.closes() && self.inner.state.writer.mode is None
            },
            r is Err ==> self.inner.journal.kept(old(self).inner.journal) && !self.inner.await_100_continue,
    {
        // Parse a full interim/final response. RFC 9110 §15.2 allows header fields on
        // 1xx responses. Bound the scratch space used while waiting for 100 Continue.
        // [port, T3] `and_then` and `map` as matches
        let ghost mut head: Option<Head> = None;
        let ghost mut seen: Bytes = input@;
        let result = match try_parse_response(host, input, MAX_AWAIT_100_RESPONSE_HEADERS) {
            Ok(Some((used, response))) => {
                proof { head = Some(response@); seen = input@.take(used as int); }
                Ok(Some((used, response.status())))
            }
            // A final status is enough to stop the upload. Leave the response
            // bytes for RecvResponse, which will finish reading the headers.
            Ok(None) => match try_parse_partial_response(host, input, MAX_AWAIT_100_RESPONSE_HEADERS) {
                Ok(Some(response)) => {
                    proof { head = Some(response@); assert(input@.take(input@.len() as int) =~= input@); }
                    Ok(Some((0, response.status())))
                }
                Ok(None) => Ok(None),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        };

        let (used, status) = match result {
            Ok(Some(response)) => response,
            Ok(None) => return Ok(0),
            Err(error) => {
                self.inner.await_100_continue = false;
                return Err(error);
            }
        };

        if status == StatusCode::SWITCHING_PROTOCOLS {
            self.inner.await_100_continue = false;
            self.inner.close_reason.push(CloseReason::ProtocolSwitch);
            self.inner.state.writer = BodyWriter::new_none();
            self.inner.journal.tick(Ghost(Event::Refuse(seen, head.unwrap())));
            return Ok(0);
        }

        if !status.is_informational() {
            self.inner.await_100_continue = false;
            self.inner.close_reason.push(CloseReason::Not100Continue);
            self.inner.state.writer = BodyWriter::new_none();
            self.inner.journal.tick(Ghost(Event::Refuse(seen, head.unwrap())));
            return Ok(0);
        }

        if used > 0 && status == StatusCode::CONTINUE {
            self.inner.await_100_continue = false;
            assert!(self.inner.state.writer.has_body());
        }

        if used > 0 {
            self.inner.journal.drop_interim(&input[..used], Ghost(head.unwrap()));
        }

        Ok(used)
    }

    /// Tell if there is any point in waiting for more data from the server.
    pub fn can_keep_await_100(&self) -> (r: bool)
        ensures r == self.inner.await_100_continue,
    {
        self.inner.await_100_continue
    }

    /// Proceed to the next state.
    pub fn proceed(self) -> (r: Result<Await100Result, Error>)
        requires self.inner.awaiting(),
        ensures
            r is Ok,
            r matches Ok(Await100Result::SendBody(c)) ==> self.inner.s().refusal is None && c.inner.sending_body() && c.inner == self.inner,
            r matches Ok(Await100Result::RecvResponse(c)) ==> self.inner.s().refusal is Some && c.inner.receiving() && c.inner.state.reader is None && c.inner == self.inner,
    {
        // We can always proceed out of Await100

        if self.inner.state.writer.has_body() {
            // TODO(martin): do i need this?
            // call.inner.call.analyze_request()?;
            let call = Call::wrap(self.inner);
            Ok(Await100Result::SendBody(call))
        } else {
            Ok(Await100Result::RecvResponse(Call::wrap(self.inner)))
        }
    }
}

} // verus!
