use vstd::prelude::*;
use crate::ports::ureq::coupling::Journal;
use crate::protocol::Http1::{can, Event};
use crate::protocol::Http1::chunked::decode;
use crate::protocol::Http1::framing::{complete, content_of, within, Framing};
use crate::protocol::Http1::fields::Bytes;

use crate::ports::ureq::body::{BodyMode, BodyReader};
use crate::ports::ureq::error::Error;

use super::state::{Cleanup, RecvBody, Redirect};
use super::{BodyState, can_end, redirects, Call, Inner, RecvBodyResult};

verus! {

broadcast use crate::ports::ureq::coupling::lemma_grows_self;

/// What `read` did: nothing, or took `taken` from the server and gave `given`, the content in it, to the caller.
pub open spec fn body_step(a: Journal, z: Journal, taken: Bytes, given: Bytes) -> bool {
    ||| taken.len() == 0 && given.len() == 0 && z.kept(a)
    ||| {
        &&& z.did(a, Event::Body(taken))
        &&& z.sent@@ == a.sent@@.push(crate::protocol::Http1::Msg::Data(given))
        &&& z.state().body == a.state().body + given
    }
}

impl Call<RecvBody> {
    /// Read the response body from `input` to `output`.
    // After an error the caller does not go on with the call (host-contract.md).
    pub fn read(&mut self, input: &[u8], output: &mut [u8]) -> (r: Result<(usize, usize), Error>)
        requires old(self).inner.reading(),
        ensures
            output@.len() == old(output)@.len(),
            self.inner == (Inner { state: BodyState { reader: self.inner.state.reader, ..old(self).inner.state }, journal: self.inner.journal, ..old(self).inner }),
            r matches Ok(n) ==> n.0 <= input@.len() && n.1 <= output@.len() && self.inner.reading()
                && body_step(old(self).inner.journal, self.inner.journal, input@.take(n.0 as int), output@.take(n.1 as int)),
            r is Err ==> self.inner.journal.kept(old(self).inner.journal) && self.inner.state.reader is Some && self.inner.state.reader.unwrap().unfinished(),
    {
        let ghost before = self.inner;
        // [port, T2] the reader is taken out and put back
        let mut rbm = self.inner.state.reader.unwrap();

        if rbm.is_ended() {
            return Ok((0, 0));
        }

        let r = rbm.read(input, output, self.inner.state.stop_on_chunk_boundary);
        self.inner.state.reader = Some(rbm);
        let (i, o) = r?;

        // [port, T11] ghost: what was read is recorded
        proof { may_read(before, rbm, input@.take(i as int), output@.take(o as int)); }
        self.inner.journal.give_body(&input[..i], &output[..o]);
        proof { still_reading(before, self.inner, rbm, input@.take(i as int)); }
        Ok((i, o))
    }

    /// Set if we are stopping on chunk boundaries.
    pub fn stop_on_chunk_boundary(&mut self, enabled: bool)
        requires old(self).inner.reading(),
        ensures
            self.inner.reading(), self.inner.journal.kept(old(self).inner.journal),
            self.inner == (Inner { state: BodyState { stop_on_chunk_boundary: enabled, ..old(self).inner.state }, ..old(self).inner }),
    {
        self.inner.state.stop_on_chunk_boundary = enabled;
    }

    /// Tell if the reading is on a chunk boundary.
    pub fn is_on_chunk_boundary(&self) -> (r: bool)
        requires self.inner.reading(),
        ensures r == (self.inner.s().framing is Chunked && decode(self.inner.s().raw).pos is Size),
    {
        let rbm = self.inner.state.reader.as_ref().unwrap();
        rbm.is_on_chunk_boundary()
    }

    /// Tell which kind of mode the response body is.
    pub fn body_mode(&self) -> (r: BodyMode)
        requires self.inner.reading(),
        ensures match self.inner.s().framing {
            Framing::Empty => r is NoBody,
            Framing::Length(n) => r matches BodyMode::LengthDelimited(left) && self.inner.s().raw.len() + left == n,
            Framing::Chunked => r is Chunked,
            Framing::UntilClose => r is CloseDelimited,
        },
    {
        self.inner.state.reader.as_ref().unwrap().body_mode()
    }

    /// Check if the response body has been fully received.
    pub fn can_proceed(&self) -> (r: bool)
        requires self.inner.reading(),
        ensures r == (complete(self.inner.s().framing, self.inner.s().raw) || self.inner.s().framing is UntilClose),
    {
        self.is_ended() || self.is_close_delimited()
    }

    fn is_ended(&self) -> (r: bool)
        requires self.inner.reading(),
        ensures r == complete(self.inner.s().framing, self.inner.s().raw),
    {
        let rbm = self.inner.state.reader.as_ref().unwrap();
        proof { assert(rbm.stands(self.inner.s().framing, self.inner.s().raw)); }
        rbm.is_ended()
    }

    /// Tell if we got an end chunk when reading chunked.
    pub fn is_ended_chunked(&self) -> (r: bool)
        requires self.inner.reading(),
        ensures r == (self.inner.s().framing is Chunked && (decode(self.inner.s().raw).pos is Trailer || decode(self.inner.s().raw).pos is End)),
    {
        let rbm = self.inner.state.reader.as_ref().unwrap();
        rbm.is_ended_chunked()
    }

    /// Tell if response body is closed delimited
    fn is_close_delimited(&self) -> (r: bool)
        requires self.inner.reading(),
        ensures r == self.inner.s().framing is UntilClose,
    {
        let rbm = self.inner.state.reader.as_ref().unwrap();
        matches!(rbm, BodyReader::CloseDelimited)
    }

    /// Proceed to the next state.
    // [port, T11] `mut self`, for the ghost record
    pub fn proceed(mut self) -> (r: Option<RecvBodyResult>)
        requires self.inner.reading(),
        ensures
            r is None ==> !complete(self.inner.s().framing, self.inner.s().raw) && !(self.inner.s().framing is UntilClose),
            r matches Some(RecvBodyResult::Redirect(c)) ==> c.inner.over() && redirects(self.inner.s().last.unwrap().head.status)
                && c.inner.journal.did(self.inner.journal, Event::Over(!c.inner.closes())) && c.inner == (Inner { journal: c.inner.journal, ..self.inner }),
            r matches Some(RecvBodyResult::Cleanup(c)) ==> c.inner.over() && !redirects(self.inner.s().last.unwrap().head.status)
                && c.inner.journal.did(self.inner.journal, Event::Over(!c.inner.closes())) && c.inner == (Inner { journal: c.inner.journal, ..self.inner }),
    {
        if !self.can_proceed() {
            return None;
        }

        proof { can_end(self.inner); }
        self.inner.journal.report(self.inner.close_reason.is_empty());
        Some(if self.inner.is_redirect() {
            RecvBodyResult::Redirect(Call::wrap(self.inner))
        } else {
            RecvBodyResult::Cleanup(Call::wrap(self.inner))
        })
    }
}

/// The reader took `b` and gave `data`: the protocol allows it, and `data` is the content in `b`.
proof fn may_read(a: Inner, rbm: BodyReader, b: Bytes, data: Bytes)
    requires
        a.reading(),
        forall|f: Framing, raw: Bytes| #[trigger] a.state.reader.unwrap().stands(f, raw) ==>
            rbm.stands(f, raw + b) && content_of(f, raw + b) == content_of(f, raw) + data,
        !complete(a.s().framing, a.s().raw),
    ensures
        can(a.journal.grammar(), a.s(), Event::Body(b)),
        content_of(a.s().framing, a.s().raw + b) == a.s().body + data,
        rbm.stands(a.s().framing, a.s().raw + b),
        !(a.s().framing is Empty),
{
    let s = a.s();
    assert(a.state.reader.unwrap().stands(s.framing, s.raw));
    if s.framing is Empty { assert(complete(s.framing, s.raw)); }
}

proof fn still_reading(a: Inner, z: Inner, rbm: BodyReader, b: Bytes)
    requires
        a.reading(), z.journal.did(a.journal, Event::Body(b)), rbm.stands(a.s().framing, a.s().raw + b),
        z == (Inner { journal: z.journal, state: super::BodyState { reader: Some(rbm), ..a.state }, ..a }),
        !(a.s().framing is Empty),
    ensures z.reading(),
{
}

} // verus!
