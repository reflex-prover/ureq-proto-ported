use vstd::prelude::*;
use crate::protocol::Http1::chunked::{self, chunk_bytes, chunk_ok, chunks_bytes, content, crlf, decode, read, Chunk, Pos, Read};
use crate::protocol::Http1::fields::{self, decimal, is_digit, is_ows, length_is, line_is, number, split, trim, trim_end, trim_start, Bytes, Name};
use crate::protocol::Http1::framing::{self, bodiless, complete, content_of, declares, framed, within, Framing, Head};

use super::chunk::Dechunker;
use super::error::Error;
use super::ext::{contains, final_coding_is_chunked};
use super::http::{field, fields as view_of, header, HeaderMap, HeaderName, HeaderValue, Line, Method};
use super::util::Writer;

verus! {

// [port, T1] visible to the specification
#[derive(Debug, Clone, Copy)]
pub struct BodyWriter {
    pub mode: SenderMode,
    pub ended: bool,
}

// [port, T10] the server's `CloseDelimited` is not ported
#[derive(Debug, Clone, Copy)]
pub enum SenderMode {
    None,
    Sized(u64),
    Chunked,
}

// This is 0x2800 in hex.
pub(crate) const DEFAULT_CHUNK_SIZE: usize = 10 * 1024;
// 4 is 0x2800 and the other + 4 is for the \r\n\r\n overhead.
pub(crate) const DEFAULT_CHUNK_OVERHEAD: usize = 4 + 4;
pub(crate) const DEFAULT_CHUNK_AND_OVERHEAD: usize = DEFAULT_CHUNK_SIZE + DEFAULT_CHUNK_OVERHEAD;

impl BodyWriter {
    /// Under framing `f`, `out` and `direct` octets sent past the client bring the body to where this writer stands.
    pub open spec fn stands(self, f: Framing, out: Bytes, direct: nat) -> bool {
        match self.mode {
            SenderMode::None => f is Empty && out.len() == 0 && direct == 0,
            SenderMode::Sized(left) => (f matches Framing::Length(n) && out.len() + direct + left == n) && (self.ended ==> left == 0),
            SenderMode::Chunked => f is Chunked && direct == 0 && decode(out).pos == if self.ended { Pos::End } else { Pos::Size },
        }
    }

    pub fn new_none() -> (r: Self)
        ensures r.stands(Framing::Empty, Seq::empty(), 0), r.mode is None, r.ended,
    {
        BodyWriter {
            mode: SenderMode::None,
            ended: true,
        }
    }

    pub fn new_chunked() -> (r: Self)
        ensures r.stands(Framing::Chunked, Seq::empty(), 0), r.mode is Chunked, !r.ended,
    {
        BodyWriter {
            mode: SenderMode::Chunked,
            ended: false,
        }
    }

    pub fn new_sized(size: u64) -> (r: Self)
        ensures r.stands(Framing::Length(size as nat), Seq::empty(), 0), r.mode == SenderMode::Sized(size), !r.ended,
    {
        BodyWriter {
            mode: SenderMode::Sized(size),
            ended: false,
        }
    }

    pub open spec fn body_left(self) -> bool { self.mode is Chunked || (self.mode matches SenderMode::Sized(n) && n > 0) }

    // [port, T10]
    pub fn has_body(&self) -> (r: bool)
        ensures r == self.body_left(),
    {
        match self.mode {
            SenderMode::Sized(n) => n > 0,
            SenderMode::Chunked => true,
            SenderMode::None => false,
        }
    }

    pub fn is_chunked(&self) -> (r: bool)
        ensures r == (self.mode is Chunked),
    {
        matches!(self.mode, SenderMode::Chunked)
    }

    // [port, T3] [port, T6] [port, T10]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn write(&mut self, input: &[u8], w: &mut Writer) -> (used: usize)
        requires
            old(w).wf(), !(old(self).mode is None), input@.len() > 0 ==> !old(self).ended,
            old(self).mode matches SenderMode::Sized(left) ==> input@.len() <= left,
        ensures
            final(w).wf(), final(w).pos >= old(w).pos, final(w).out@.len() == old(w).out@.len(),
            final(final(w).out)@ == final(old(w).out)@,
            final(w).written() == old(w).written() + final(w).written().skip(old(w).pos as int),
            used <= input@.len(), writes_on(*old(self), *final(self), input@, used as int, final(w).written().skip(old(w).pos as int)),
            forall|f: Framing, out: Bytes, direct: nat| #[trigger] old(self).stands(f, out, direct) ==>
                final(self).stands(f, out + final(w).written().skip(old(w).pos as int), direct),
    {
        let ghost w0 = w.written();
        let ghost p0 = w.pos as int;
        let ghost me = *self;
        match &mut self.mode {
            SenderMode::None => unreachable!(),
            SenderMode::Sized(left) => {
                let left_usize = (*left).min(usize::MAX as u64) as usize;
                let to_write = w.available().min(input.len()).min(left_usize);

                let success = w.put(&input[..to_write]);
                assert!(success);

                *left -= to_write as u64;

                if *left == 0 {
                    self.ended = true;
                }
                proof { assert(w.written().skip(p0) =~= input@.take(to_write as int)); assert(w.written() =~= w0 + w.written().skip(p0)); }

                to_write
            }
            SenderMode::Chunked => {
                let mut input_used = 0;

                if input.is_empty() {
                    if !self.ended && self.finish(w) {
                        self.ended = true;
                    }
                    proof {
                        let added = w.written().skip(p0);
                        assert(w.written() =~= w0 + added);
                        assert(input@.take(0) =~= Seq::empty());
                        if w.pos == p0 { assert(added =~= Seq::empty()); } else { assert(added =~= last_chunk()); last_chunk_ends(); }
                        assert forall|f: Framing, out: Bytes, direct: nat| #[trigger] me.stands(f, out, direct) implies
                            self.stands(f, out + added, direct) by {
                            if w.pos == p0 { assert(out + added =~= out); }
                            else { assert(added =~= last_chunk()); last_chunk_ends(); chunked::read_append(Pos::Size, out, added); }
                        }
                    }
                } else {
                    input_used = write_chunks(input, w);
                    proof {
                        let added = w.written().skip(p0);
                        assert(w.written() =~= w.written().take(p0) + added);
                        chunks_read(added, input@.take(input_used as int));
                        assert forall|f: Framing, out: Bytes, direct: nat| #[trigger] me.stands(f, out, direct) implies
                            self.stands(f, out + added, direct) by { chunked::read_append(Pos::Size, out, added); }
                    }
                }

                input_used
            }
        }
    }

    // [port, T6]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn finish(&self, w: &mut Writer) -> (r: bool)
        requires old(w).wf(), self.mode is Chunked,
        ensures
            final(w).wf(), final(w).out@.len() == old(w).out@.len(), final(final(w).out)@ == final(old(w).out)@,
            final(w).written() == if r { old(w).written() + last_chunk() } else { old(w).written() },
    {
        if self.is_chunked() {
            // [port, T4] a byte string as an array
            let success = w.put(&[b'0', b'\r', b'\n', b'\r', b'\n']);
            proof { assert([b'0', b'\r', b'\n', b'\r', b'\n']@ =~= last_chunk()); }
            if !success {
                return false;
            }
        }
        true
    }

    // [port, T4] [port, T7] [port, T9]
    pub(crate) fn body_header(&self) -> (r: (HeaderName, HeaderValue))
        requires !(self.mode is None),
        ensures
            self.mode is Chunked ==> r.0 is TRANSFER_ENCODING && r.1@ == fields::chunked_token(),
            self.mode matches SenderMode::Sized(n) ==> r.0 is CONTENT_LENGTH && number(r.1@) == Some(n as nat),
    {
        match self.mode {
            SenderMode::None => unreachable!(),
            SenderMode::Sized(size) => (
                header::CONTENT_LENGTH,
                HeaderValue(decimal_bytes(size)),
            ),
            SenderMode::Chunked => (
                header::TRANSFER_ENCODING,
                HeaderValue::from_slice(&chunked_bytes()),
            ),
        }
    }

    pub(crate) fn is_ended(&self) -> (r: bool)
        ensures r == self.ended,
    {
        self.ended
    }

    pub(crate) fn left_to_send(&self) -> (r: Option<u64>)
        ensures r == (match self.mode { SenderMode::Sized(v) => Some(v), _ => None }),
    {
        match self.mode {
            SenderMode::Sized(v) => Some(v),
            _ => None,
        }
    }

    // [port, T10]
    pub(crate) fn consume_direct_write(&mut self, amount: usize)
        requires old(self).mode matches SenderMode::Sized(left) && amount <= left,
        ensures
            old(self).mode matches SenderMode::Sized(left) && *self == (BodyWriter { mode: SenderMode::Sized((left - amount) as u64), ended: old(self).ended || amount == left }),
            forall|f: Framing, out: Bytes, direct: nat| #[trigger] old(self).stands(f, out, direct) ==> self.stands(f, out, direct + amount as nat),
    {
        match &mut self.mode {
            SenderMode::None => unreachable!(),
            SenderMode::Sized(left) => {
                *left -= amount as u64;

                if *left == 0 {
                    self.ended = true;
                }
            }
            SenderMode::Chunked => unreachable!(),
        }
    }
}

// [port, T10] `calculate_chunk_overhead` is not ported: it is unused

/// `n` octets in chunks of 10240, each with up to four digits of size and two line ends, fit in `room`.
pub open spec fn chunks_fit(n: nat, room: nat) -> bool {
    (n / 10240) * 10248 + (if n % 10240 > 0 { n % 10240 + 8 } else { 0 }) <= room
}

pub(crate) fn calculate_max_input(output_len: usize) -> (r: usize)
    ensures r <= output_len, chunks_fit(r as nat, output_len as nat), !chunks_fit(r as nat + 1, output_len as nat),
{
    let chunks = output_len / DEFAULT_CHUNK_AND_OVERHEAD;
    let remaining = output_len % DEFAULT_CHUNK_AND_OVERHEAD;

    // We can safely assume remaining is < DEFAULT_CHUNK_AND_OVERHEAD which requires
    // DEFAULT_CHUNK_HEX number of chars to write. Thus whatever the remaining length is,
    // it will fit into DEFAULT_CHUNK_HEX + 4 (for the \r\n overhead)
    let tail = remaining.saturating_sub(DEFAULT_CHUNK_OVERHEAD);

    proof {
        assert(chunks * DEFAULT_CHUNK_SIZE + tail <= output_len) by (nonlinear_arith)
            requires chunks == output_len / DEFAULT_CHUNK_AND_OVERHEAD, tail <= output_len % DEFAULT_CHUNK_AND_OVERHEAD,
                DEFAULT_CHUNK_AND_OVERHEAD == 10248, DEFAULT_CHUNK_SIZE == 10240;
        assert(0 <= chunks * DEFAULT_CHUNK_SIZE) by (nonlinear_arith) requires chunks >= 0, DEFAULT_CHUNK_SIZE == 10240;
        max_fits(output_len as int, chunks as int, remaining as int, tail as int);
    }
    chunks * DEFAULT_CHUNK_SIZE + tail
}

proof fn max_fits(n: int, chunks: int, rest: int, tail: int)
    requires 0 <= n, chunks == n / 10248, rest == n % 10248, tail == if rest >= 8 { rest - 8 } else { 0 },
    ensures chunks_fit((chunks * 10240 + tail) as nat, n as nat), !chunks_fit((chunks * 10240 + tail + 1) as nat, n as nat),
{
}

/// [port, T3] The empty `while` loop of `write`; its condition is the body here.
#[verifier::deprecated_postcondition_mut_ref_style(false)]
fn write_chunks(input: &[u8], w: &mut Writer) -> (input_used: usize)
    requires old(w).wf(), input@.len() > 0,
    ensures
        final(w).wf(), final(w).pos >= old(w).pos, final(w).out@.len() == old(w).out@.len(),
        final(final(w).out)@ == final(old(w).out)@,
        input_used <= input@.len(),
        final(w).written().take(old(w).pos as int) == old(w).written(),
        in_chunks(final(w).written().skip(old(w).pos as int), input@.take(input_used as int)),
{
    let ghost p0 = w.pos as int;
    let ghost w0 = w.written();
    let mut input_used: usize = 0;
    // The chunk size might be smaller than the entire input, in which case
    // we continue to send chunks frome the same input.
    let mut more = true;
    proof {
        assert(w0.skip(p0) =~= Seq::empty()); assert(input@.take(0) =~= Seq::empty()); assert(w0.take(p0) =~= w0);
        no_chunks();
        assert(input.len() == input@.len());
    }
    while more
        invariant
            w.wf(), 0 <= p0 <= w.pos, w.out@.len() == old(w).out@.len(), final(w.out)@ == final(old(w).out)@,
            input_used <= input@.len(), more ==> input_used < input@.len(), input@.len() <= usize::MAX,
            w.written().take(p0) == w0,
            in_chunks(w.written().skip(p0), input@.take(input_used as int)),
        decreases input@.len() - input_used + if more { 1int } else { 0 },
    {
        let ghost before = w.written();
        let ghost used = input_used as int;
        let rest = &input[input_used..];
        more = write_chunk(rest, &mut input_used, w, DEFAULT_CHUNK_SIZE);
        proof { joined(before, w.written(), p0, input@, used, input_used as int); }
    }
    input_used
}

/// Chunks after chunks.
proof fn joined(a: Bytes, b: Bytes, p: int, input: Bytes, u: int, v: int)
    requires
        0 <= p <= a.len() <= b.len(), b.take(a.len() as int) == a, 0 <= u <= v <= input.len(),
        in_chunks(a.skip(p), input.take(u)), in_chunks(b.skip(a.len() as int), input.skip(u).take(v - u)),
    ensures
        b.take(p) == a.take(p),
        in_chunks(b.skip(p), input.take(v)),
{
    assert(b.take(p) =~= b.take(a.len() as int).take(p));
    assert(b.skip(p) =~= b.take(a.len() as int).skip(p) + b.skip(a.len() as int));
    more_chunks(a.skip(p), input.take(u), b.skip(a.len() as int), input.skip(u).take(v - u));
    assert(input.take(v) =~= input.take(u) + input.skip(u).take(v - u));
}

// [port, T6]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
fn write_chunk(input: &[u8], input_used: &mut usize, w: &mut Writer, max_chunk: usize) -> (r: bool)
    requires old(w).wf(), input@.len() > 0, max_chunk > 0, *old(input_used) + input@.len() <= usize::MAX,
    ensures
        final(w).wf(), final(w).pos >= old(w).pos, final(w).out@.len() == old(w).out@.len(),
        final(final(w).out)@ == final(old(w).out)@,
        final(w).written().take(old(w).pos as int) == old(w).written(),
        *old(input_used) <= *final(input_used) <= *old(input_used) + input@.len(),
        r ==> *old(input_used) < *final(input_used) < *old(input_used) + input@.len(),
        in_chunks(final(w).written().skip(old(w).pos as int), input@.take(*final(input_used) - *old(input_used))),
{
    // 5 is the smallest possible overhead
    let available = w.available().saturating_sub(5);

    let to_write = input.len().min(max_chunk).min(available);

    let ghost w0 = w.written();
    // [fix F6: undisclosed]
    if to_write == 0 {
        proof { no_chunks(); assert(w.written().skip(w.pos as int) =~= Seq::empty()); assert(input@.take(0) =~= Seq::empty()); assert(w0.take(w.pos as int) =~= w0); }
        return false;
    }

    let success = put_chunk(w, &input[..to_write]);
    proof {
        let p = old(w).pos as int;
        if success {
            let c = Chunk { line: choose|l: Bytes| #[trigger] sized_line(l, to_write as nat) && w.written() == w0 + chunk_bytes(Chunk { line: l, data: input@.take(to_write as int) }), data: input@.take(to_write as int) };
            one_chunk(c);
            assert(w.written().skip(p) =~= chunk_bytes(c));
        } else {
            no_chunks();
            assert(w.written().skip(p) =~= Seq::empty());
            assert(input@.take(0) =~= Seq::empty());
        }
        assert(w.written().take(p) =~= w0);
    }

    if success {
        *input_used += to_write;
    }

    // write another chunk?
    success && input.len() > to_write
}

pub open spec fn sized_line(l: Bytes, n: nat) -> bool { chunked::all_hex(l) && chunked::hex(l) == n }

/// [port, T6] The closure `write_chunk` gives to `try_write`: its writes in order, and the position put back if one
/// does not fit.
#[verifier::deprecated_postcondition_mut_ref_style(false)]
fn put_chunk(w: &mut Writer, data: &[u8]) -> (success: bool)
    requires old(w).wf(), data@.len() > 0,
    ensures
        final(w).wf(), final(w).pos >= old(w).pos, final(w).out@.len() == old(w).out@.len(),
        final(final(w).out)@ == final(old(w).out)@,
        !success ==> final(w).written() == old(w).written() && final(w).pos == old(w).pos,
        success ==> exists|l: Bytes| #[trigger] sized_line(l, data@.len())
            && final(w).written() == old(w).written() + chunk_bytes(Chunk { line: l, data: data@ }),
{
    let ghost w0 = w.written();
    let pos = w.len();
    let nl = [b'\r', b'\n'];
    proof { assert(nl@ =~= crlf()); assert(data.len() == data@.len()); }
    // chunk length
    let size = hex_bytes(data.len());
    let mut success = w.put(size.as_slice());
    if success {
        success = w.put(&nl);
    }
    // chunk
    if success {
        success = w.put(data);
    }
    // chunk end
    if success {
        success = w.put(&nl);
    }
    if !success {
        proof { assert(w.written().take(pos as int) =~= w0); }
        w.back_to(pos);
    }
    proof {
        if success {
            assert(sized_line(size@, data@.len()));
            assert(w.written() =~= w0 + chunk_bytes(Chunk { line: size@, data: data@ }));
        }
    }
    success
}

// [port, T1] visible to the specification
#[derive(Clone, Copy)]
pub enum BodyReader {
    /// No body is expected either due to the status or method.
    NoBody,
    /// Delimited by content-length.
    /// The value is what's left to receive.
    LengthDelimited(u64),
    /// Chunked transfer encoding
    Chunked(Dechunker),
    /// Expect remote to close at end of body.
    CloseDelimited,
}

/// Kind of body
#[derive(Debug, Clone, Copy, PartialEq, Eq, Structural)]
pub enum BodyMode {
    /// No body is expected either due to the status or method.
    NoBody,
    /// Delimited by content-length.
    /// The value is what's left to receive.
    LengthDelimited(u64),
    /// Chunked transfer encoding
    Chunked,
    /// Expect remote to close at end of body.
    CloseDelimited,
}

/// `sent` is `given` in chunks as a sender writes them: the size in hex digits, and nothing else on its line (RFC 9112
/// section 7.1).
pub open spec fn in_chunks(sent: Bytes, given: Bytes) -> bool {
    exists|cs: Seq<Chunk>| {
        &&& sent == #[trigger] chunks_bytes(cs) && content(cs) == given
        &&& forall|i: int| 0 <= i < cs.len() ==> strict(#[trigger] cs[i])
    }
}

pub open spec fn strict(c: Chunk) -> bool { c.data.len() > 0 && sized_line(c.line, c.data.len()) }

/// One write of body content: from `input`, `used` octets went out as `sent`, and the writer went from `a` to `z`. Only
/// an empty input ends a chunked body, and what ends it is the last chunk with no trailer.
pub open spec fn writes_on(a: BodyWriter, z: BodyWriter, input: Bytes, used: int, sent: Bytes) -> bool {
    match a.mode {
        SenderMode::None => false,
        SenderMode::Sized(left) => sent == input.take(used) && z == (BodyWriter { mode: SenderMode::Sized((left - used) as u64), ended: a.ended || used == left }),
        SenderMode::Chunked => if input.len() == 0 {
            used == 0 && (z == a && sent.len() == 0 || !a.ended && z == (BodyWriter { ended: true, ..a }) && sent == last_chunk())
        } else {
            z == a && in_chunks(sent, input.take(used))
        },
    }
}

proof fn no_chunks()
    ensures in_chunks(Seq::empty(), Seq::empty()),
{
    let cs = Seq::<Chunk>::empty();
    assert(chunks_bytes(cs) == Seq::<u8>::empty() && content(cs) == Seq::<u8>::empty());
}

proof fn one_chunk(c: Chunk)
    requires strict(c),
    ensures in_chunks(chunk_bytes(c), c.data),
{
    let cs = seq![c];
    reveal_with_fuel(chunks_bytes, 2);
    reveal_with_fuel(content, 2);
    assert(cs.drop_first() =~= Seq::empty());
    assert(chunks_bytes(cs) =~= chunk_bytes(c));
    assert(content(cs) =~= c.data);
}

proof fn chunks_add(a: Seq<Chunk>, b: Seq<Chunk>)
    ensures chunks_bytes(a + b) == chunks_bytes(a) + chunks_bytes(b), content(a + b) == content(a) + content(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(chunks_bytes(a) + chunks_bytes(b) =~= chunks_bytes(b));
        assert(content(a) + content(b) =~= content(b));
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        assert((a + b)[0] == a[0]);
        chunks_add(a.drop_first(), b);
        assert(chunks_bytes(a + b) =~= chunks_bytes(a) + chunks_bytes(b));
        assert(content(a + b) =~= content(a) + content(b));
    }
}

proof fn more_chunks(s: Bytes, g: Bytes, s2: Bytes, g2: Bytes)
    requires in_chunks(s, g), in_chunks(s2, g2),
    ensures in_chunks(s + s2, g + g2),
{
    let a = choose|cs: Seq<Chunk>| s == #[trigger] chunks_bytes(cs) && content(cs) == g && forall|i: int| 0 <= i < cs.len() ==> strict(#[trigger] cs[i]);
    let b = choose|cs: Seq<Chunk>| s2 == #[trigger] chunks_bytes(cs) && content(cs) == g2 && forall|i: int| 0 <= i < cs.len() ==> strict(#[trigger] cs[i]);
    chunks_add(a, b);
    assert forall|i: int| 0 <= i < (a + b).len() implies strict(#[trigger] (a + b)[i]) by {
        if i < a.len() { assert((a + b)[i] == a[i]); } else { assert((a + b)[i] == b[i - a.len()]); }
    }
}

/// A recipient reads them as the content.
proof fn chunks_read(s: Bytes, g: Bytes)
    requires in_chunks(s, g),
    ensures read(Pos::Size, s) == (Read { out: g, pos: Pos::Size }),
{
    let cs = choose|cs: Seq<Chunk>| s == #[trigger] chunks_bytes(cs) && content(cs) == g && forall|i: int| 0 <= i < cs.len() ==> strict(#[trigger] cs[i]);
    assert forall|i: int| 0 <= i < cs.len() implies chunk_ok(#[trigger] cs[i]) by { assert(strict(cs[i])); hex_line(cs[i].line); }
    chunked::read_chunks(cs);
}

impl BodyReader {
    /// A chunked body whose end was not read.
    pub open spec fn unfinished(self) -> bool { self matches BodyReader::Chunked(d) && !(d is Ended) }

    /// The framing a fresh reader is for.
    pub open spec fn framing(self) -> Framing {
        match self {
            BodyReader::NoBody => Framing::Empty,
            BodyReader::LengthDelimited(n) => Framing::Length(n as nat),
            BodyReader::Chunked(_) => Framing::Chunked,
            BodyReader::CloseDelimited => Framing::UntilClose,
        }
    }

    /// Under framing `f`, the octets `raw` of the body bring a reader to here.
    pub open spec fn stands(self, f: Framing, raw: Bytes) -> bool {
        match self {
            BodyReader::NoBody => f is Empty && raw.len() == 0,
            BodyReader::LengthDelimited(left) => f matches Framing::Length(n) && raw.len() + left == n,
            BodyReader::Chunked(d) => f is Chunked && d.wf() && decode(raw).pos == d.at(),
            BodyReader::CloseDelimited => f is UntilClose,
        }
    }

    pub open spec fn ready(self) -> bool { self matches BodyReader::Chunked(d) ==> d.wf() }

    pub fn body_mode(&self) -> (r: BodyMode)
        ensures r == (match self {
            BodyReader::NoBody => BodyMode::NoBody,
            BodyReader::LengthDelimited(v) => BodyMode::LengthDelimited(*v),
            BodyReader::Chunked(_) => BodyMode::Chunked,
            BodyReader::CloseDelimited => BodyMode::CloseDelimited,
        }),
    {
        match self {
            BodyReader::NoBody => BodyMode::NoBody,
            // TODO(martin): if we read body_mode at the wrong time, this v is
            // not the total length, but the the remaining.
            BodyReader::LengthDelimited(v) => BodyMode::LengthDelimited(*v),
            BodyReader::Chunked(_) => BodyMode::Chunked,
            BodyReader::CloseDelimited => BodyMode::CloseDelimited,
        }
    }

    // https://datatracker.ietf.org/doc/html/rfc2616#section-4.3
    pub fn for_response(
        http10: bool,
        method: &Method,
        status_code: u16,
        force_recv: bool,
        headers: &HeaderMap,
    ) -> (r: Result<Self, Error>)
        ensures
            r matches Ok(b) ==> b.stands(b.framing(), Seq::empty()) && framed(method@, force_recv,
                Head { version: if http10 { framing::Version::V10 } else { framing::Version::V11 }, status: status_code as nat, fields: headers@ },
                b.framing()),
    {
        let header_defined = Self::header_defined(http10, headers)?.unwrap_or(Self::CloseDelimited);

        // Is body mode being defined in headers?
        let body_mode_defined = header_defined.body_mode() != BodyMode::CloseDelimited;

        // Are we allowed to receive a body?
        let body_allowed = response_body_allowed(method, status_code);

        if body_mode_defined && (body_allowed || force_recv) {
            // Response contains a body header (even Content-Length: 0)
            // and expects a body or is forcing a body.
            Ok(header_defined)
        } else if !body_mode_defined && body_allowed {
            // Response has no body header but a body might follow.
            // Assume close-delimited body.
            Ok(header_defined)
        } else {
            Ok(Self::NoBody)
        }
    }

    // [port, T7]
    fn header_defined(http10: bool, headers: &HeaderMap) -> (r: Result<Option<Self>, Error>)
        ensures
            r matches Ok(o) ==> {
                let h = Head { version: if http10 { framing::Version::V10 } else { framing::Version::V11 }, status: 0, fields: headers@ };
                &&& o matches Some(b) ==> !(b is CloseDelimited) && declares(h, b.framing()) && b.stands(b.framing(), Seq::empty())
                &&& o is None ==> declares(h, Framing::UntilClose)
            },
    {
        let content_length = parse_content_length(&headers.0)?;

        // [fix F1: undisclosed]
        if contains(&headers.0, header::TRANSFER_ENCODING) {
            let chunked = final_coding_is_chunked(&headers.0);

            if chunked && !http10 {
                return Ok(Some(Self::Chunked(Dechunker::new())));
            }

            return Ok(None);
        }

        if let Some(len) = content_length {
            return Ok(Some(Self::LengthDelimited(len)));
        }

        Ok(None)
    }

    /// A request is allowed to have a body based solely upon it's method. A response,
    /// however, requires a number of factors to be examined. This function checks these
    /// factors.
    pub fn read(
        &mut self,
        src: &[u8],
        dst: &mut [u8],
        stop_on_chunk_boundary: bool,
    ) -> (r: Result<(usize, usize), Error>)
        requires old(self).ready(),
        ensures
            dst@.len() == old(dst)@.len(),
            r matches Ok(n) ==> {
                &&& n.0 <= src@.len() && n.1 <= dst@.len()
                &&& forall|f: Framing, raw: Bytes| #[trigger] old(self).stands(f, raw) ==> {
                    &&& self.stands(f, raw + src@.take(n.0 as int))
                    &&& content_of(f, raw + src@.take(n.0 as int)) == content_of(f, raw) + dst@.take(n.1 as int)
                }
            },
            r is Err ==> self.unfinished(),
    {
        let ghost me = *self;
        // unwrap is ok because we can't be in state RECV_BODY without setting it.
        let part = match self {
            BodyReader::LengthDelimited(_) => self.read_limit(src, dst),
            BodyReader::Chunked(_) => self.read_chunked(src, dst, stop_on_chunk_boundary),
            BodyReader::NoBody => {
                proof { nothing_read(*self, src@, dst@); }
                return Ok((0, 0));
            }
            BodyReader::CloseDelimited => self.read_unlimit(src, dst),
        }?;

        // [port, T10] `log_data(&src[..part.0])`
        proof {
            let s = src@.take(part.0 as int);
            assert forall|f: Framing, raw: Bytes| #[trigger] me.stands(f, raw) implies
                self.stands(f, raw + s) && content_of(f, raw + s) == content_of(f, raw) + dst@.take(part.1 as int) by {
                if f is Chunked { chunked::read_append(Pos::Size, raw, s); }
            }
        }

        Ok(part)
    }

    fn read_limit(&mut self, src: &[u8], dst: &mut [u8]) -> (r: Result<(usize, usize), Error>)
        requires *old(self) is LengthDelimited,
        ensures
            r is Ok, dst@.len() == old(dst)@.len(), *self is LengthDelimited,
            r matches Ok(n) && n.0 == n.1 && n.0 <= src@.len() && n.0 <= dst@.len() && src@.take(n.0 as int) == dst@.take(n.0 as int)
                && self->LengthDelimited_0 + n.0 == old(self)->LengthDelimited_0,
    {
        let left = match self {
            BodyReader::LengthDelimited(v) => v,
            _ => unreachable!(),
        };
        let left_usize = (*left).min(usize::MAX as u64) as usize;

        let to_read = src.len().min(dst.len()).min(left_usize);

        dst[..to_read].copy_from_slice(&src[..to_read]);

        *left -= to_read as u64;
        proof { assert(src@.take(to_read as int) =~= dst@.take(to_read as int)); }

        Ok((to_read, to_read))
    }

    #[verifier::loop_isolation(false)]
    fn read_chunked(
        &mut self,
        src: &[u8],
        dst: &mut [u8],
        stop_on_chunk_boundary: bool,
    ) -> (r: Result<(usize, usize), Error>)
        requires *old(self) is Chunked, old(self).ready(),
        ensures
            dst@.len() == old(dst)@.len(),
            r matches Ok(n) ==> {
                &&& *self is Chunked && self->Chunked_0.wf() && n.0 <= src@.len() && n.1 <= dst@.len()
                &&& read(old(self)->Chunked_0.at(), src@.take(n.0 as int)) == (Read { out: dst@.take(n.1 as int), pos: self->Chunked_0.at() })
            },
            r is Err ==> self.unfinished(),
    {
        let dechunker = match self {
            BodyReader::Chunked(v) => v,
            _ => unreachable!(),
        };
        let ghost from = dechunker.at();

        let mut input_used = 0;
        let mut output_used = 0;
        proof { assert(src@.take(0) =~= Seq::empty()); assert(dst@.take(0) =~= Seq::empty()); assert(src.len() == src@.len()); assert(dst.len() == dst@.len()); }

        loop
            invariant
                dechunker.wf(), input_used <= src@.len(), output_used <= dst@.len(), chunked::settled(from),
                dst@.len() == old(dst)@.len(), src@.len() == src.len(), dst@.len() <= usize::MAX,
                read(from, src@.take(input_used as int)) == (Read { out: dst@.take(output_used as int), pos: dechunker.at() }),
            decreases src@.len() - input_used,
        {
            let ghost (i0, o0, d0) = (input_used as int, output_used as int, dst@);
            let ghost now = dechunker.at();
            let (i, o) = dechunker.parse_input(&src[input_used..], &mut dst[output_used..])?;

            input_used += i;
            output_used += o;
            proof {
                let s = src@.skip(i0).take(i as int);
                assert(src@.take(i0 + i) =~= src@.take(i0) + s);
                chunked::read_append(from, src@.take(i0), s);
                assert(dst@.take(o0 + o) =~= d0.take(o0) + dst@.skip(o0).take(o as int));
            }

            if i == 0 || input_used == src.len() || output_used == dst.len() {
                break;
            }

            if dechunker.is_ended() {
                break;
            }

            if stop_on_chunk_boundary && dechunker.is_on_chunk_boundary() {
                break;
            }
        }

        Ok((input_used, output_used))
    }

    fn read_unlimit(&mut self, src: &[u8], dst: &mut [u8]) -> (r: Result<(usize, usize), Error>)
        ensures
            r is Ok, dst@.len() == old(dst)@.len(), *self == *old(self),
            r matches Ok(n) && n.0 == n.1 && n.0 <= src@.len() && n.0 <= dst@.len() && src@.take(n.0 as int) == dst@.take(n.0 as int),
    {
        let to_read = src.len().min(dst.len());

        dst[..to_read].copy_from_slice(&src[..to_read]);
        proof { assert(src@.take(to_read as int) =~= dst@.take(to_read as int)); }

        Ok((to_read, to_read))
    }

    pub fn is_ended(&self) -> (r: bool)
        ensures forall|f: Framing, raw: Bytes| #[trigger] self.stands(f, raw) ==> r == complete(f, raw),
    {
        match self {
            BodyReader::NoBody => true,
            BodyReader::LengthDelimited(v) => *v == 0,
            BodyReader::Chunked(v) => v.is_ended(),
            BodyReader::CloseDelimited => false,
        }
    }

    pub fn is_ended_chunked(&self) -> (r: bool)
        ensures r == (self matches BodyReader::Chunked(d) && (d.at() is Trailer && !(d is Trailer) || d.at() is End)),
    {
        match self {
            BodyReader::Chunked(v) => v.is_ending() || v.is_ended(),
            _ => false,
        }
    }

    pub(crate) fn is_on_chunk_boundary(&self) -> (r: bool)
        ensures r == (self matches BodyReader::Chunked(d) && d.at() is Size),
    {
        match self {
            BodyReader::NoBody => false,
            BodyReader::LengthDelimited(_) => false,
            BodyReader::Chunked(v) => v.is_on_chunk_boundary(),
            BodyReader::CloseDelimited => false,
        }
    }
}

/// A request is allowed to have a body based solely upon it's method. A response,
/// however, requires a number of factors to be examined. This function checks these
/// factors.
// [port, T7]
pub fn response_body_allowed(method: &Method, status_code: u16) -> (r: bool)
    ensures r == !bodiless(method@, status_code as nat),
{
    // [port, T3] `(a..=b).contains(&x)` as comparisons
    let is_success = 200 <= status_code && status_code <= 299;
    let is_informational = 100 <= status_code && status_code <= 199;

    // https://datatracker.ietf.org/doc/html/rfc2616#section-4.3
    // All responses to the HEAD request method
    // MUST NOT include a message-body, even though the presence of entity-
    // header fields might lead one to believe they do.
    let body_not_allowed = *method == Method::HEAD ||
            // A client MUST ignore any Content-Length or Transfer-Encoding
            // header fields received in a successful response to CONNECT.
            is_success && *method == Method::CONNECT ||
            // All 1xx (informational), 204 (no content), and 304 (not modified) responses
            // MUST NOT include a message-body.
            is_informational ||
            matches!(status_code, 204 | 304);

    !body_not_allowed
}

/// Parse the `Content-Length` of a message from all of its header lines.
///
/// This follows RFC 9110 §8.6 and RFC 9112 §6.3 the way libcurl does.
// [port, T3] `headers.get_all(CONTENT_LENGTH)` and the two `for` loops as index loops
pub(crate) fn parse_content_length(lines: &Vec<Line>) -> (r: Result<Option<u64>, Error>)
    ensures
        r matches Ok(None) ==> !fields::has(view_of(lines@), Name::ContentLength),
        r matches Ok(Some(n)) ==> length_is(view_of(lines@), n as nat),
{
    let mut result: Option<u64> = None;

    let mut i: usize = 0;
    while i < lines.len()
        invariant
            i <= lines@.len(),
            result is None ==> forall|j: int| 0 <= j < i ==> (#[trigger] view_of(lines@)[j]).name != Name::ContentLength,
            result matches Some(n) ==> {
                &&& exists|j: int| 0 <= j < i && (#[trigger] view_of(lines@)[j]).name == Name::ContentLength
                &&& forall|j: int| 0 <= j < i && (#[trigger] view_of(lines@)[j]).name == Name::ContentLength ==> line_is(view_of(lines@)[j].value, n as nat)
            },
        decreases lines@.len() - i,
    {
        proof { assert(view_of(lines@)[i as int] == field(lines@[i as int])); }
        if lines[i].0.is(&header::CONTENT_LENGTH) {
            result = Some(parse_content_length_line(lines[i].1.as_bytes(), result)?);
        }
        i += 1;
    }

    Ok(result)
}

/// [port, T3] The inner loop: `for element in value.as_bytes().split(|b| *b == b',')`.
fn parse_content_length_line(value: &[u8], prev: Option<u64>) -> (r: Result<u64, Error>)
    ensures r matches Ok(n) ==> line_is(value@, n as nat) && (prev matches Some(p) ==> p == n),
{
    let mut result = prev;
    let mut start: usize = 0;
    let mut i: usize = 0;
    proof { assert(value@.take(0) =~= Seq::empty()); assert(value@.subrange(0, 0) =~= Seq::empty()); }
    loop
        invariant
            start <= i <= value@.len(),
            split(value@.take(i as int)).len() > 0,
            split(value@.take(i as int)).last() == value@.subrange(start as int, i as int),
            split(value@.take(i as int)).len() > 1 ==> result is Some,
            prev is Some ==> result == prev,
            forall|k: int| 0 <= k < split(value@.take(i as int)).len() - 1
                ==> number(#[trigger] split(value@.take(i as int))[k]) == Some(result.unwrap() as nat),
        decreases value@.len() - i,
    {
        let ghost before = split(value@.take(i as int));
        if i == value.len() || value[i] == b',' {
            let element = &value[start..i];
            let n = parse_content_length_value(element)?;

            if let Some(prev) = result {
                if prev != n {
                    return Err(Error::TooManyContentLengthHeaders);
                }
            }

            result = Some(n);
            if i == value.len() {
                proof {
                    assert(value@.take(i as int) =~= value@);
                    assert forall|k: int| 0 <= k < split(value@).len() implies number(#[trigger] split(value@)[k]) == Some(n as nat) by {
                        if k == split(value@).len() - 1 { assert(split(value@)[k] == before.last()); }
                    }
                }
                return Ok(n);
            }
            start = i + 1;
        }
        proof {
            let t = value@.take(i + 1);
            assert(t.drop_last() =~= value@.take(i as int));
            assert(t.last() == value@[i as int]);
            assert(value@.subrange(i + 1, i + 1) =~= Seq::empty());
            if value@[i as int] != 0x2c {
                assert(value@.subrange(start as int, i + 1) =~= value@.subrange(start as int, i as int).push(value@[i as int]));
            }
            assert forall|k: int| 0 <= k < split(t).len() - 1 implies number(#[trigger] split(t)[k]) == Some(result.unwrap() as nat) by {
                if k < before.len() - 1 { assert(split(t)[k] == before[k]); }
                else { assert(split(t)[k] == before.last()); }
            }
        }
        i += 1;
    }
}

/// Parse one `Content-Length` value: `1*DIGIT` with optional surrounding
/// whitespace, nothing else.
///
/// This is the grammar a sender must produce (RFC 9110 §8.6), so it is what
/// the outgoing request and response analyzers use. The list tolerance in
/// [`parse_content_length`] is for received messages only.
pub(crate) fn parse_content_length_value(value: &[u8]) -> (r: Result<u64, Error>)
    ensures r matches Ok(n) ==> number(value@) == Some(n as nat),
{
    let trimmed = trim_ows(value);

    if trimmed.is_empty() {
        return Err(Error::BadContentLengthHeader);
    }

    // [port, T9] `all(u8::is_ascii_digit)`, `str::from_utf8` and `parse::<u64>` as one loop
    // A number too large for u64 fails to parse.
    let mut n: u64 = 0;
    let mut i: usize = 0;
    while i < trimmed.len()
        invariant
            i <= trimmed@.len(), decimal(trimmed@.take(i as int)) == n,
            forall|j: int| 0 <= j < i ==> is_digit(#[trigger] trimmed@[j]),
        decreases trimmed@.len() - i,
    {
        let b = trimmed[i];
        if b < b'0' || b > b'9' {
            return Err(Error::BadContentLengthHeader);
        }
        let Some(high) = n.checked_mul(10) else { return Err(Error::BadContentLengthHeader) };
        let Some(sum) = high.checked_add((b - b'0') as u64) else { return Err(Error::BadContentLengthHeader) };
        proof {
            let v = trimmed@.take(i + 1);
            assert(v.drop_last() =~= trimmed@.take(i as int));
            assert(v.last() == b);
        }
        n = sum;
        i += 1;
    }
    proof { assert(trimmed@.take(i as int) =~= trimmed@); }
    Ok(n)
}

/// Strip optional whitespace (SP / HTAB) from both ends.
pub(crate) fn trim_ows(mut b: &[u8]) -> (r: &[u8])
    ensures r@ == trim(b@),
{
    let ghost b0 = b@;
    // [port, T3] slice patterns with `..` as index tests
    while b.len() > 0 && (b[0] == b' ' || b[0] == b'\t')
        invariant trim_start(b@) == trim_start(b0),
        decreases b@.len(),
    {
        proof { assert(b@.skip(1) =~= b@.drop_first()); }
        b = &b[1..];
    }
    proof { assert(trim_start(b@) == b@); }
    while b.len() > 0 && (b[b.len() - 1] == b' ' || b[b.len() - 1] == b'\t')
        invariant trim_end(b@) == trim(b0),
        decreases b@.len(),
    {
        proof { assert(b@.take(b@.len() - 1) =~= b@.drop_last()); }
        b = &b[..b.len() - 1];
    }
    b
}

// ---- octets the writer produces ----

// [port, T4] `b"chunked"`: Verus does not relate a byte string to its octets
pub(crate) fn chunked_bytes() -> (r: [u8; 7])
    ensures r@ == fields::chunked_token(),
{
    let r = [b'c', b'h', b'u', b'n', b'k', b'e', b'd'];
    proof { assert(r@ =~= fields::chunked_token()); }
    r
}

pub open spec fn last_chunk() -> Bytes { seq![0x30u8, 0x0d, 0x0a, 0x0d, 0x0a] }

proof fn last_chunk_ends()
    ensures read(Pos::Size, last_chunk()) == (Read { out: Seq::empty(), pos: Pos::End }),
{
    let zero = seq![0x30u8];
    hex_line(zero);
    assert(chunked::hex(zero) == 0) by { reveal_with_fuel(chunked::hex, 2); assert(zero.drop_last() =~= Seq::empty()); }
    let cs = Seq::<Chunk>::empty();
    let ts = Seq::<Bytes>::empty();
    assert(last_chunk() =~= chunked::chunks_bytes(cs) + (zero + crlf()) + chunked::trailer_bytes(ts) + crlf());
    chunked::decodes_grammar(last_chunk(), cs, zero, ts);
}

/// [port, T9] `write!(w, "{:0x?}", n)`: `n` in lower-case hex, no leading zero.
fn hex_bytes(n: usize) -> (r: Vec<u8>)
    ensures chunked::all_hex(r@), chunked::hex(r@) == n,
    decreases n,
{
    let d = (n % 16) as u8;
    let b = if d < 10 { b'0' + d } else { b'a' + (d - 10) };
    let mut v = if n >= 16 { hex_bytes(n / 16) } else { Vec::new() };
    let ghost v0 = v@;
    v.push(b);
    proof {
        assert(v@.drop_last() =~= v0);
        assert(chunked::hex_digit(b) == d);
        assert(chunked::hex(v0) == n / 16);
        assert(chunked::is_hex(b));
        assert forall|i: int| 0 <= i < v@.len() implies chunked::is_hex(#[trigger] v@[i]) by { if i < v0.len() { assert(v@[i] == v0[i]); } }
    }
    v
}

/// [port, T9] `size.to_string()`.
fn decimal_bytes(n: u64) -> (r: Vec<u8>)
    ensures fields::all_digits(r@), decimal(r@) == n, number(r@) == Some(n as nat),
    decreases n,
{
    let b = b'0' + (n % 10) as u8;
    let mut v = if n >= 10 { decimal_bytes(n / 10) } else { Vec::new() };
    let ghost v0 = v@;
    v.push(b);
    proof {
        assert(v@.drop_last() =~= v0);
        assert(decimal(v0) == n / 10);
        assert(v@.last() == b && b - 0x30 == n % 10);
        assert forall|i: int| 0 <= i < v@.len() implies is_digit(#[trigger] v@[i]) by { if i < v0.len() { assert(v@[i] == v0[i]); } }
        assert(trim(v@) == v@) by { assert(is_digit(v@[0])); assert(is_digit(v@[v@.len() - 1])); }
    }
    v
}

/// Hex digits alone are a chunk-size line.
proof fn hex_line(l: Bytes)
    requires chunked::all_hex(l),
    ensures chunked::plain_line(l), chunked::size_of(l) == Some(chunked::hex(l)),
{
    let s = l + crlf();
    assert forall|j: int| 0 <= j < l.len() implies !(#[trigger] s[j] == chunked::cr() && s[j + 1] == chunked::lf()) by {
        assert(s[j] == l[j] && chunked::is_hex(l[j]));
    }
    no_ext(l);
    assert(trim(l) == l) by { assert(chunked::is_hex(l[0])); assert(chunked::is_hex(l[l.len() - 1])); }
}

proof fn no_ext(l: Bytes)
    requires forall|i: int| 0 <= i < l.len() ==> chunked::is_hex(#[trigger] l[i]),
    ensures chunked::before_ext(l) == l,
    decreases l.len(),
{
    if l.len() > 0 {
        assert(chunked::is_hex(l[0]));
        let r = l.drop_first();
        assert forall|i: int| 0 <= i < r.len() implies chunked::is_hex(#[trigger] r[i]) by { assert(r[i] == l[i + 1]); }
        no_ext(r);
        assert(l =~= seq![l[0]] + r);
    }
}

proof fn nothing_read(b: BodyReader, src: Bytes, dst: Bytes)
    ensures forall|f: Framing, raw: Bytes| #[trigger] b.stands(f, raw) ==>
        b.stands(f, raw + src.take(0)) && content_of(f, raw + src.take(0)) == content_of(f, raw) + dst.take(0),
{
    assert forall|f: Framing, raw: Bytes| #[trigger] b.stands(f, raw) implies
        b.stands(f, raw + src.take(0)) && content_of(f, raw + src.take(0)) == content_of(f, raw) + dst.take(0) by {
        assert(raw + src.take(0) =~= raw);
        assert(content_of(f, raw) + dst.take(0) =~= content_of(f, raw));
    }
}

} // verus!
