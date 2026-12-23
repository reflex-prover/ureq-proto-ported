use vstd::prelude::*;
use crate::protocol::Http1::{can, cut_ok, Event};
use crate::protocol::Http1::fields::{self, close_token, lists, line_lists, Bytes, Name};
use crate::protocol::Http1::framing::{complete, content_of, framed, interim, persists, Framing, Head};

use crate::ports::ureq::body::BodyReader;
use crate::ports::ureq::close_reason::CloseReason;
use crate::ports::ureq::coupling::Journal;
use crate::ports::ureq::error::Error;
use crate::ports::ureq::ext;
use crate::ports::ureq::http::{header, HeaderValue, Method, Response, StatusCode, Version};
use crate::ports::ureq::parser::{grammar, try_parse_partial_response, try_parse_response, HeadParser};

use super::amended::one_token;
use super::prepare::{close_bytes, keep_alive_bytes};
use super::state::{Cleanup, RecvBody, RecvResponse, Redirect};
use super::{BodyState, can_end, redirects, Call, Inner, RecvResponseResult, MAX_RESPONSE_HEADERS};

verus! {

broadcast use crate::ports::ureq::coupling::lemma_grows_self;

/// What `try_response` did: nothing, dropped an interim response, or gave the final one to the caller. Only a caller
/// that allows it gets a head that was cut short, and only when no whole head is there.
pub open spec fn response_step(a: Inner, b: Inner, input: Bytes, used: int, given: Option<Response>, allowed: bool) -> bool {
    let taken = input.take(used);
    match given {
        None => b.journal.kept(a.journal) && taken.len() == 0
            || exists|h: Head| #[trigger] b.journal.did(a.journal, Event::Interim(taken, h)),
        Some(r) => allowed && taken == input && cut_ok(a.journal.grammar(), input, r@) && b.journal.did(a.journal, Event::Cut(input, r@))
            || exists|f: Framing| #[trigger] b.journal.did(a.journal, Event::Final(taken, r@, f)),
    }
}

/// All else about the call is as it was.
pub open spec fn only_answered(a: Inner, z: Inner) -> bool {
    &&& z.request == a.request && z.analyzed == a.analyzed
    &&& z.force_recv_body == a.force_recv_body && z.force_send_body == a.force_send_body
    &&& z.state == (BodyState { reader: z.state.reader, ..a.state })
    &&& z == (Inner { await_100_continue: z.await_100_continue, close_reason: z.close_reason, status: z.status, location: z.location, journal: z.journal, state: z.state, ..a })
}

impl Call<RecvResponse> {
    /// Try reading a response from the input.
    // The caller asks only while there is no response, `!can_proceed` (host-contract.md).
    // [port, T3] [port, T4] [port, T6] [port, T7]
    pub fn try_response<H: HeadParser>(
        &mut self,
        host: &H,
        input: &[u8],
        allow_partial_redirect: bool,
    ) -> (r: Result<(usize, Option<Response>), Error>)
        requires
            old(self).inner.receiving(), old(self).inner.state.reader is None,
            old(self).inner.journal.grammar() == grammar(host),
        ensures
            self.inner.receiving(), self.inner.journal.grammar() == grammar(host),
            only_answered(old(self).inner, self.inner),
            r matches Ok(p) ==> (p.1 is None ==>
                self.inner == (Inner { await_100_continue: self.inner.await_100_continue, journal: self.inner.journal, ..old(self).inner })),
            r matches Ok(p) ==> p.0 <= input@.len() && (p.1 is None == self.inner.state.reader is None)
                && response_step(old(self).inner, self.inner, input@, p.0 as int, p.1, allow_partial_redirect),
            r is Err ==> self.inner == old(self).inner && self.inner.journal.kept(old(self).inner.journal),
    {
        hide(Inner::receiving);
        hide(can);
        hide(framed);
        hide(persists);
        hide(cut_ok);
        hide(Inner::base);
        hide(Journal::did);
        hide(Journal::inv);
        hide(fields::last_line);
        proof { waits(self.inner); }
        let maybe_response = self.do_try_response(host, input, allow_partial_redirect)?;

        let (input_used, response) = match maybe_response {
            Some(v) => v,
            // Not enough input for a full response yet
            None => return Ok((0, None)),
        };
        let ghost b = input@.take(input_used as int);
        proof { cut_redirects(self.inner.journal.grammar(), b, response@); }

        // Handle all 1xx informational responses according to RFC 9110.
        // These can happen in several scenarios:
        // 1. A "delayed" 100-continue when we used Expect: 100-continue but the server
        //    did not produce the response in time while we were in the Await100 state.
        // 2. An unsolicited 1xx response from a server that sends it regardless of
        //    whether the client requested it (e.g., on a regular GET request).
        // 3. Other informational responses like 102 Processing or 103 Early Hints.
        //
        // According to RFC 9110, all 1xx responses are informational and should be
        // consumed by clients, with the exception of 101 Switching Protocols.
        let status = response.status();

        if status == StatusCode::CONTINUE {
            // Consume 100 Continue and clear the await flag for delayed 100-continue
            self.inner.await_100_continue = false;
            proof { may_drop(old(self).inner, b, response@); }
            self.inner.journal.drop_interim(&input[..input_used], Ghost(response@));
            proof { still_waits(old(self).inner, self.inner, b, response@); }
            return Ok((input_used, None));
        } else if status == StatusCode::SWITCHING_PROTOCOLS {
            // 101 is special: mark connection so it won't be returned to pool,
            // but return the response to the caller (don't consume it).
            self.inner.close_reason.push(CloseReason::ProtocolSwitch);
            // Fall through to return the response
        } else if status.is_informational() {
            // Other 1xx (102 Processing, 103 Early Hints, etc.): consume and wait for final response
            proof { may_drop(old(self).inner, b, response@); }
            self.inner.journal.drop_interim(&input[..input_used], Ghost(response@));
            proof { still_waits(old(self).inner, self.inner, b, response@); }
            return Ok((input_used, None));
        }

        let ghost e = if (self.inner.journal.grammar().head)(b) == Some(response@) {
            Event::Final(b, response@, self.inner.state.reader.unwrap().framing())
        } else {
            Event::Cut(b, response@)
        };
        proof { if e is Cut { assert(b =~= input@); } }
        self.take_response(&input[..input_used], &response, Ghost(old(self).inner), Ghost(e));

        Ok((input_used, Some(response)))
    }

    /// The end of `try_response`: the final response is noted and recorded.
    // [port, T3] [port, T11]
    fn take_response(&mut self, bytes: &[u8], response: &Response, Ghost(a): Ghost<Inner>, Ghost(e): Ghost<Event>)
        requires arrived(a, old(self).inner, e, response@), e matches Event::Final(b, _, _) ==> b == bytes@, e matches Event::Cut(b, _) ==> b == bytes@,
        ensures
            self.inner.receiving(), only_answered(a, self.inner), self.inner.journal.grammar() == a.journal.grammar(),
            self.inner.state == old(self).inner.state, self.inner.journal.did(a.journal, e),
    {
        proof { waits(a); base_stays(a, self.inner); }
        self.note_response(response);
        proof { may_answer(a, self.inner, e, response@); }
        let ghost before = self.inner;
        self.inner.journal.give_response(bytes, response, Ghost(e));
        proof { now_answered(a, before, self.inner, e, response@); }
    }

    /// The part of `try_response` that keeps what the caller may ask later: the status, the target, the reasons to close.
    // [port, T3] [port, T4]
    fn note_response(&mut self, response: &Response)
        requires old(self).inner.base(), old(self).inner.close_reason@.len() <= 3 || old(self).inner.close_reason@.len() == 4 && response@.status == 101,
        ensures
            self.inner == (Inner { close_reason: self.inner.close_reason, status: self.inner.status, location: self.inner.location, ..old(self).inner }),
            self.inner.status == Some(StatusCode(response.status.0)),
            (match self.inner.location { Some(v) => Some(v@), None => None }) == fields::last_line(response@.fields, Name::Location),
            old(self).inner.closes() ==> self.inner.closes(), self.inner.close_reason@.len() <= old(self).inner.close_reason@.len() + if response@.status == 101 { 1int } else { 2 },
            !self.inner.closes() ==> response@.status == 101 || persists(self.inner.request@, response@),
    {
        let status = response.status();
        self.inner.status = Some(response.status());
        let is_connect = *self.inner.request.method() == Method::CONNECT;
        if is_connect && status.is_success() {
            self.inner.close_reason.push(CloseReason::ConnectTunnel);
        }
        // We want the last Location header.
        self.inner.location = match response.headers().last(&header::LOCATION) {
            Some(v) => Some(v.clone()),
            None => None,
        };

        let headers = response.headers();
        let has_close = ext::has(&headers.0, header::CONNECTION, &close_bytes());
        let has_keep_alive = ext::has(&headers.0, header::CONNECTION, &keep_alive_bytes());
        // [fix F2: undisclosed]
        let has_coding = ext::contains(&headers.0, header::TRANSFER_ENCODING);
        let is_http10 = response.version() == Version::HTTP_10;
        if has_close {
            self.inner.close_reason.push(CloseReason::ServerConnectionClose);
        } else if is_http10 && (!has_keep_alive || has_coding) {
            self.inner.close_reason.push(CloseReason::Http10DefaultClose);
        }
    }

    // [port, T3] [port, T4] [port, T6] [port, T7]
    fn do_try_response<H: HeadParser>(
        &mut self,
        host: &H,
        input: &[u8],
        allow_partial_redirect: bool,
    ) -> (r: Result<Option<(usize, Response)>, Error>)
        requires
            old(self).inner.receiving(), old(self).inner.state.reader is None,
            old(self).inner.journal.grammar() == grammar(host),
        ensures
            !(r matches Ok(Some(_))) ==> self.inner == old(self).inner,
            r matches Ok(Some(p)) ==> p.0 <= input@.len() && {
                let b = input@.take(p.0 as int);
                let g = grammar(host);
                &&& self.inner == (Inner { state: self.inner.state, ..old(self).inner })
                &&& self.inner.state == (BodyState { reader: self.inner.state.reader, ..old(self).inner.state })
                &&& if (g.head)(b) == Some(p.1@) {
                    if interim(p.1@.status) { self.inner == old(self).inner && b.len() > 0 } else {
                        &&& self.inner.state.reader matches Some(d) && d.stands(d.framing(), Seq::empty())
                            && framed(self.inner.request@.method, self.inner.force_recv_body, p.1@, d.framing())
                    }
                } else {
                    p.0 == input@.len() && allow_partial_redirect && cut_ok(g, b, p.1@) && self.inner.state.reader == Some(BodyReader::NoBody)
                }
            },
    {
        // ~3k for 100 headers
        let (input_used, response) = match try_parse_response(host, input, MAX_RESPONSE_HEADERS)? {
            Some(v) => v,
            None => {
                // The caller decides whether to allow a partial parse.
                if !allow_partial_redirect {
                    return Ok(None);
                }

                // TODO(martin): I don't like this code. The mission is to be correct HTTP/1.1
                // and this is a hack to allow for broken servers.
                //
                // As a special case, to handle broken servers that does a redirect without
                // the final trailing \r\n, we try parsing the response as partial, and
                // if it is a redirect, we can allow the request to continue.
                let Some(mut r) = try_parse_partial_response(host, input, MAX_RESPONSE_HEADERS)? else {
                    return Ok(None);
                };
                let ghost p = r@;

                // An empty Location leaves the response body for the caller.
                let has_target = match r.headers().last(&header::LOCATION) {
                    Some(v) => !v.is_empty(),
                    None => false,
                };
                if !r.status().is_redirection() || !has_target {
                    return Ok(None);
                }

                // Insert a synthetic connection: close, since the connection is
                // not valid after using a partial request.
                r.headers.insert(header::CONNECTION, HeaderValue::from_slice(&close_bytes()));

                // Without a complete header boundary we cannot read a body.
                // This opt-in workaround follows immediately and closes the socket.
                self.inner.state.reader = Some(BodyReader::NoBody);
                proof {
                    assert(input@.take(input@.len() as int) =~= input@);
                    let f = r@.fields;
                    one_token(close_token());
                    assert(fields::same_token(fields::trim(fields::split(close_token())[0]), close_token()));
                    assert(line_lists(f[f.len() - 1].value, close_token()));
                    assert forall|n: int| 0 <= n <= input@.len() implies (grammar(host).head)(#[trigger] input@.take(n)) is None by {
                        assert(host.head(input@.take(n)) is None);
                    }
                    assert(cut_ok(grammar(host), input@, r@));
                }
                return Ok(Some((input.len(), r)));
            }
        };

        // [port, T10] `log_data(&input[..input_used])`

        let http10 = response.version() == Version::HTTP_10;
        let status = response.status().as_u16();

        // [fix F3: undisclosed]
        if response.status().is_informational() && response.status() != StatusCode::SWITCHING_PROTOCOLS {
            // RFC 9110 §15.2 allows header fields on 1xx; ignore them.
            return Ok(Some((input_used, response)));
        }

        let force_recv = self.inner.force_recv_body;
        let recv_body_mode = BodyReader::for_response(
            http10,
            self.inner.request.method(),
            status,
            force_recv,
            response.headers(),
        )?;

        self.inner.state.reader = Some(recv_body_mode);

        Ok(Some((input_used, response)))
    }

    /// Check if we have received a response.
    pub fn can_proceed(&self) -> (r: bool)
        ensures r == self.inner.state.reader is Some,
    {
        self.inner.state.reader.is_some()
    }

    /// Tell if response body is closed delimited
    fn is_close_delimited(&self) -> (r: bool)
        requires self.inner.state.reader is Some,
        ensures r == self.inner.state.reader.unwrap() is CloseDelimited,
    {
        let rbm = self.inner.state.reader.as_ref().unwrap();
        matches!(rbm, BodyReader::CloseDelimited)
    }

    /// Proceed to the next state.
    pub fn proceed(mut self) -> (r: Option<RecvResponseResult>)
        requires self.inner.receiving(),
        ensures
            r is None ==> self.inner.state.reader is None,
            r matches Some(RecvResponseResult::RecvBody(c)) ==> c.inner.reading()
                && c.inner == (Inner { close_reason: c.inner.close_reason, ..self.inner }) && !complete(self.inner.s().framing, self.inner.s().raw),
            r matches Some(RecvResponseResult::Redirect(c)) ==> c.inner.over() && redirects(self.inner.s().last.unwrap().head.status)
                && c.inner.journal.did(self.inner.journal, Event::Over(!c.inner.closes()))
                && c.inner == (Inner { journal: c.inner.journal, ..self.inner }) && complete(self.inner.s().framing, self.inner.s().raw),
            r matches Some(RecvResponseResult::Cleanup(c)) ==> c.inner.over() && !redirects(self.inner.s().last.unwrap().head.status)
                && c.inner.journal.did(self.inner.journal, Event::Over(!c.inner.closes()))
                && c.inner == (Inner { journal: c.inner.journal, ..self.inner }) && complete(self.inner.s().framing, self.inner.s().raw),
    {
        if !self.can_proceed() {
            return None;
        }

        let has_response_body = self.inner.state.need_response_body();

        if has_response_body {
            if self.is_close_delimited() {
                self.inner
                    .close_reason
                    .push(CloseReason::CloseDelimitedBody);
            }

            Some(RecvResponseResult::RecvBody(Call::wrap(self.inner)))
        } else {
            proof { can_end(self.inner); }
            self.inner.journal.report(self.inner.close_reason.is_empty());
            Some(if self.inner.is_redirect() {
                RecvResponseResult::Redirect(Call::wrap(self.inner))
            } else {
                RecvResponseResult::Cleanup(Call::wrap(self.inner))
            })
        }
    }

    /// Convert the state to receive a body despite method.
    // The caller asks before there is a response: afterwards it has no effect upstream either (host-contract.md).
    pub fn force_recv_body(&mut self)
        requires old(self).inner.receiving(), old(self).inner.state.reader is None,
        ensures
            self.inner.receiving(), self.inner.state.reader is None,
            self.inner == (Inner { force_recv_body: true, journal: self.inner.journal, ..old(self).inner }),
            self.inner.journal.did(old(self).inner.journal, Event::Force),
    {
        self.inner.force_recv_body = true;
        self.inner.journal.tick(Ghost(Event::Force));
    }
}

proof fn base_stays(a: Inner, m: Inner)
    requires a.base(), m.request == a.request, m.journal == a.journal, a.closes() ==> m.closes(),
    ensures m.base(),
{
}

/// What a call that awaits its response has, for the steps below.
proof fn waits(a: Inner)
    requires a.receiving(), a.state.reader is None,
    ensures a.base(), a.close_reason@.len() <= 3, a.journal.inv(),
{
}

proof fn cut_redirects(g: crate::protocol::Http1::Grammar, b: Bytes, h: Head)
    ensures cut_ok(g, b, h) ==> !interim(h.status),
{
}

proof fn may_drop(a: Inner, b: Bytes, h: Head)
    requires a.receiving(), a.state.reader is None, (a.journal.grammar().head)(b) == Some(h), interim(h.status), b.len() > 0,
    ensures can(a.journal.grammar(), a.s(), Event::Interim(b, h)),
{
}

proof fn still_waits(a: Inner, z: Inner, b: Bytes, h: Head)
    requires
        a.receiving(), a.state.reader is None, z.journal.did(a.journal, Event::Interim(b, h)),
        z == (Inner { await_100_continue: z.await_100_continue, journal: z.journal, ..a }),
    ensures z.receiving(), z.journal.grammar() == a.journal.grammar(),
{
}

/// The head `h` arrived after `a`, and `e` is what is to be recorded.
spec fn arrived(a: Inner, m: Inner, e: Event, h: Head) -> bool {
    &&& a.receiving() && a.state.reader is None && only_answered(a, m) && m.journal == a.journal
    &&& m.close_reason@.len() <= if h.status == 101 { 4int } else { 3 }
    &&& (a.closes() || h.status == 101 ==> m.closes())
    &&& answers(a, m, e, h)
}

/// The reader is the one for the head, and the head is what the host makes of the octets.
spec fn answers(a: Inner, m: Inner, e: Event, h: Head) -> bool {
    match e {
        Event::Final(b, r, f) => (a.journal.grammar().head)(b) == Some(h) && r == h && !interim(h.status)
            && (m.state.reader matches Some(d) && d.framing() == f && d.stands(f, Seq::empty()))
            && framed(m.request@.method, m.force_recv_body, h, f),
        Event::Cut(b, r) => r == h && cut_ok(a.journal.grammar(), b, h) && m.state.reader == Some(BodyReader::NoBody),
        _ => false,
    }
}

/// The call took note of the head `h` after `a`, and `e` is to be recorded.
spec fn noted(a: Inner, m: Inner, e: Event, h: Head) -> bool {
    &&& a.receiving() && a.state.reader is None && only_answered(a, m) && m.journal == a.journal
    &&& m.status is Some && m.status.unwrap()@ == h.status
    &&& (match m.location { Some(v) => Some(v@), None => None }) == fields::last_line(h.fields, Name::Location)
    &&& (a.closes() ==> m.closes()) && m.close_reason@.len() <= 5
    &&& !m.closes() ==> persists(m.request@, h)
    &&& answers(a, m, e, h)
}

proof fn may_answer(a: Inner, m: Inner, e: Event, h: Head)
    requires noted(a, m, e, h),
    ensures can(m.journal.grammar(), m.s(), e),
{
}

proof fn now_answered(a: Inner, m: Inner, z: Inner, e: Event, h: Head)
    requires noted(a, m, e, h), z == (Inner { journal: z.journal, ..m }), z.journal.did(m.journal, e),
    ensures z.receiving(), only_answered(a, z), z.journal.grammar() == a.journal.grammar(),
{
    let s = z.s();
    assert(s.raw =~= Seq::empty());
    assert(content_of(Framing::Chunked, Seq::<u8>::empty()) =~= Seq::<u8>::empty());
    assert(s.body =~= Seq::empty());
}

} // verus!
