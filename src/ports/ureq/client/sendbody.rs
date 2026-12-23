use vstd::prelude::*;
use crate::protocol::Http1::fields::Bytes;
use crate::protocol::Http1::{advance, can, request_complete, request_within, Event, State};
use crate::protocol::Http1::framing::{request_declares, within, Framing, Req};

use crate::ports::ureq::body::{chunks_fit, calculate_max_input, writes_on, BodyWriter, SenderMode};
use crate::ports::ureq::coupling::Journal;
use crate::ports::ureq::error::Error;
use crate::ports::ureq::util::Writer;

use super::state::{RecvResponse, SendBody};
use super::{BodyState, Call, Inner};

verus! {

broadcast use crate::ports::ureq::coupling::lemma_grows_self;

impl Call<SendBody> {
    /// Write request body from `input` to `output`.
    pub fn write(&mut self, input: &[u8], output: &mut [u8]) -> (r: Result<(usize, usize), Error>)
        requires old(self).inner.sending_body(),
        ensures
            self.inner.sending_body(), output@.len() == old(output)@.len(),
            self.inner == (Inner { state: BodyState { writer: self.inner.state.writer, ..old(self).inner.state }, journal: self.inner.journal, ..old(self).inner }),
            r matches Ok(n) ==> n.0 <= input@.len() && n.1 <= output@.len()
                && writes_on(old(self).inner.state.writer, self.inner.state.writer, input@, n.0 as int, output@.take(n.1 as int))
                && self.inner.journal.did(old(self).inner.journal, Event::Write(output@.take(n.1 as int))),
            r is Err ==> self.inner == old(self).inner && self.inner.journal.kept(old(self).inner.journal),
    {
        // [port, T11] `hide` is for the proof only
        hide(Inner::sending_body);
        hide(can);
        hide(writes_on);
        hide(Journal::did);
        hide(Journal::inv);
        proof { about_to_write(self.inner); }
        let mut w = Writer::new(output);

        if !input.is_empty() && self.inner.state.writer.is_ended() {
            return Err(Error::BodyContentAfterFinish);
        }

        if let Some(left) = self.inner.state.writer.left_to_send() {
            if input.len() as u64 > left {
                return Err(Error::BodyLargerThanContentLength);
            }
        }

        let ghost before = self.inner;
        let input_used = self.inner.state.writer.write(input, &mut w);
        let output_used = w.len();
        let ghost written = w.written();

        proof {
            assert(written.skip(0) =~= written);
            may_write(before, self.inner.state.writer, written);
        }
        self.inner.journal.send_body(&output[..output_used]);
        proof {
            assert(output@.take(output_used as int) =~= written);
            still_writes(before, self.inner, written, input@, input_used as int);
        }

        Ok((input_used, output_used))
    }

    /// Helper to avoid copying memory.
    pub fn consume_direct_write(&mut self, amount: usize) -> (r: Result<(), Error>)
        requires old(self).inner.sending_body(),
        ensures
            self.inner.sending_body(),
            self.inner == (Inner { state: BodyState { writer: self.inner.state.writer, ..old(self).inner.state }, journal: self.inner.journal, ..old(self).inner }),
            r is Ok ==> (old(self).inner.state.writer.mode matches SenderMode::Sized(left) && amount <= left
                && self.inner.state.writer == (BodyWriter { mode: SenderMode::Sized((left - amount) as u64), ended: old(self).inner.state.writer.ended || amount == left })),
            r is Ok ==> self.inner.journal.did(old(self).inner.journal, Event::Direct(amount as nat)),
            r is Err ==> self.inner == old(self).inner && self.inner.journal.kept(old(self).inner.journal),
    {
        if let Some(left) = self.inner.state.writer.left_to_send() {
            if amount as u64 > left {
                return Err(Error::BodyLargerThanContentLength);
            }
        } else {
            return Err(Error::BodyIsChunked);
        }

        let ghost before = self.inner;
        self.inner.state.writer.consume_direct_write(amount);
        self.inner.journal.tick(Ghost(Event::Direct(amount as nat)));
        proof {
            let s = before.s();
            let f = choose|f: Framing| #[trigger] request_declares(before.request@, f) && before.state.writer.stands(f, s.out, s.direct);
            assert(request_declares(self.inner.request@, f) && self.inner.state.writer.stands(f, s.out, s.direct + amount as nat));
        }

        Ok(())
    }

    /// Calculate the max amount of input we can transfer to fill the `output_len`.
    pub fn calculate_max_input(&self, output_len: usize) -> (r: usize)
        ensures if self.inner.state.writer.mode is Chunked { chunks_fit(r as nat, output_len as nat) && !chunks_fit(r as nat + 1, output_len as nat) } else { r == output_len },
    {
        // For non-chunked, the entire output can be used.
        if !self.is_chunked() {
            return output_len;
        }

        calculate_max_input(output_len)
    }

    /// Test if call is chunked.
    pub fn is_chunked(&self) -> (r: bool)
        ensures r == (self.inner.state.writer.mode is Chunked),
    {
        self.inner.state.writer.is_chunked()
    }

    /// Check whether the request body is fully sent.
    pub fn can_proceed(&self) -> (r: bool)
        ensures r == self.inner.state.writer.ended,
    {
        self.inner.state.writer.is_ended()
    }

    /// Proceed to the next state.
    // [port, T11] `mut self`, for the ghost record
    pub fn proceed(mut self) -> (r: Option<Call<RecvResponse>>)
        requires self.inner.sending_body(),
        ensures
            r is None ==> !self.inner.state.writer.ended,
            r matches Some(c) ==> c.inner.receiving() && c.inner.state.reader is None && c.inner.journal.did(self.inner.journal, Event::Sent)
                && c.inner == (Inner { journal: c.inner.journal, ..self.inner }),
    {
        if !self.can_proceed() {
            return None;
        }

        proof {
            let s = self.inner.s();
            let f = choose|f: Framing| #[trigger] request_declares(self.inner.request@, f) && self.inner.state.writer.stands(f, s.out, s.direct);
            assert(request_declares(s.req.unwrap(), f));
            assert(request_complete(s));
        }
        self.inner.journal.tick(Ghost(Event::Sent));
        Some(Call::wrap(self.inner))
    }
}

/// What `write` needs of a call that sends its body.
proof fn about_to_write(a: Inner)
    requires a.sending_body(),
    ensures
        !(a.state.writer.mode is None), a.journal.inv(),
        forall|z: BodyWriter, input: Bytes, used: int, sent: Bytes| #[trigger] writes_on(a.state.writer, z, input, used, sent) ==> !(z.mode is None),
{
}

/// What the writer wrote is within the body declared.
proof fn may_write(a: Inner, w: crate::ports::ureq::body::BodyWriter, written: Bytes)
    requires
        a.sending_body(), !(w.mode is None),
        forall|f: Framing| #[trigger] a.state.writer.stands(f, a.s().out, a.s().direct) ==> w.stands(f, a.s().out + written, a.s().direct),
    ensures can(a.journal.grammar(), a.s(), Event::Write(written)),
{
    let s = a.s();
    let f = choose|f: Framing| #[trigger] request_declares(a.request@, f) && a.state.writer.stands(f, s.out, s.direct);
    stays_within(advance(s, Event::Write(written)), a.request@, w, f);
}

/// Where a writer stands, the body is within what the request declares.
proof fn stays_within(s: State, r: Req, w: crate::ports::ureq::body::BodyWriter, f: Framing)
    requires s.req == Some(r), request_declares(r, f), w.stands(f, s.out, s.direct), !(w.mode is None),
    ensures request_within(s),
{
    if f is Chunked { assert(within(f, s.out)); }
}

/// The writer wrote `written`, and stands behind it.
proof fn still_writes(a: Inner, z: Inner, written: Bytes, input: Bytes, used: int)
    requires
        a.sending_body(), z == (Inner { state: BodyState { writer: z.state.writer, ..a.state }, journal: z.journal, ..a }),
        writes_on(a.state.writer, z.state.writer, input, used, written), z.journal.did(a.journal, Event::Write(written)),
        forall|f: Framing| #[trigger] a.state.writer.stands(f, a.s().out, a.s().direct) ==> z.state.writer.stands(f, a.s().out + written, a.s().direct),
    ensures z.sending_body(),
{
    let s = a.s();
    let f = choose|f: Framing| #[trigger] request_declares(a.request@, f) && a.state.writer.stands(f, s.out, s.direct);
    assert(request_declares(z.request@, f) && z.state.writer.stands(f, s.out + written, s.direct));
}

} // verus!
