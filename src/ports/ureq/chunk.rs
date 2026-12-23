use vstd::prelude::*;
use crate::protocol::Http1::chunked::{self, Pos as At, Read, read, line_at};
use crate::protocol::Http1::fields::trim;

use super::error::Error;
use super::body::trim_ows;
use super::util::{find_crlf, first_cr_line};

verus! {

// [port, T1] visible to the specification, with structural equality
#[derive(Debug, Clone, Copy, PartialEq, Eq, Structural)]
pub enum Dechunker {
    Size,
    Chunk(usize),
    CrLf,
    Ending,
    Trailer,
    Ended,
}

#[derive(Debug)]
struct Pos {
    index_in: usize,
    index_out: usize,
}

impl Dechunker {
    /// Where in the grammar this state stands.
    pub open spec fn at(self) -> At {
        match self {
            Dechunker::Size => At::Size,
            Dechunker::Chunk(n) => At::Data(n as nat),
            Dechunker::CrLf => At::DataEnd,
            Dechunker::Ending | Dechunker::Trailer => At::Trailer,
            Dechunker::Ended => At::End,
        }
    }

    pub open spec fn some_left(self) -> bool { self matches Dechunker::Chunk(n) ==> n > 0 }

    /// `Trailer` is left again within the call that enters it.
    pub open spec fn wf(self) -> bool { self.some_left() && !(self is Trailer) }

    /// A trailer field is there in full.
    spec fn trailer_ahead(self, src: Seq<u8>, pos: Pos) -> bool {
        self is Trailer ==> exists|i: int| i > 0 && first_cr_line(src.skip(pos.index_in as int), i)
    }

    /// From `old`, reading `src` up to `pos.index_in` gave `dst` up to `pos.index_out` and led here.
    spec fn reached(self, old: Self, src: Seq<u8>, dst: Seq<u8>, pos: Pos) -> bool {
        &&& self.some_left() && pos.index_in <= src.len() && pos.index_out <= dst.len()
        &&& read(old.at(), src.take(pos.index_in as int)) == (Read { out: dst.take(pos.index_out as int), pos: self.at() })
    }

    pub fn new() -> (r: Self)
        ensures r.wf(), r.at() is Size,
    {
        Dechunker::Size
    }

    pub fn parse_input(&mut self, src: &[u8], dst: &mut [u8]) -> (r: Result<(usize, usize), Error>)
        requires old(self).wf(),
        ensures
            dst@.len() == old(dst)@.len(),
            r matches Ok(n) ==> {
                &&& self.wf() && n.0 <= src@.len() && n.1 <= old(dst)@.len()
                &&& read(old(self).at(), src@.take(n.0 as int))
                    == (Read { out: dst@.take(n.1 as int), pos: self.at() })
                &&& dst@.skip(n.1 as int) == old(dst)@.skip(n.1 as int)
            },
            r is Err ==> !(*self is Ended),
    {
        let mut pos = Pos {
            index_in: 0,
            index_out: 0,
        };
        proof { assert(src@.take(0) =~= Seq::empty()); assert(dst@.take(0) =~= Seq::empty()); }

        loop
            invariant
                self.reached(*old(self), src@, dst@, pos), old(self).wf(), self.trailer_ahead(src@, pos),
                dst@.len() == old(dst)@.len(),
                forall|j: int| pos.index_out <= j < dst@.len() ==> #[trigger] dst@[j] == old(dst)@[j],
            ensures self.wf(),
            decreases src@.len() - pos.index_in, (if *self is Ending { 1int } else { 0int }),
        {
            let more = match self {
                Dechunker::Size => self.read_size(src, &mut pos, Ghost(*old(self)), Ghost(dst@))?,
                Dechunker::Chunk(_) => self.read_data(src, dst, &mut pos, Ghost(*old(self)))?,
                Dechunker::CrLf => self.expect_crlf(src, &mut pos, Ghost(*old(self)), Ghost(dst@))?,
                Dechunker::Ending => self.trailer_or_ended(src, &mut pos, Ghost(*old(self)), Ghost(dst@))?,
                Dechunker::Trailer => self.trailer(src, &mut pos, Ghost(*old(self)), Ghost(dst@))?,
                Dechunker::Ended => false,
            };

            if !more {
                break;
            }
        }

        proof { assert(dst@.skip(pos.index_out as int) =~= old(dst)@.skip(pos.index_out as int)); }
        Ok((pos.index_in, pos.index_out))
    }

    pub fn is_on_chunk_boundary(&self) -> (r: bool)
        ensures r == (self is Size),
    {
        *self == Self::Size
    }

    pub fn is_ended(&self) -> (r: bool)
        ensures r == (self is Ended),
    {
        matches!(self, Self::Ended)
    }

    pub fn is_ending(&self) -> (r: bool)
        ensures r == (self is Ending),
    {
        matches!(self, Self::Ending)
    }

    fn read_size(&mut self, src: &[u8], pos: &mut Pos, Ghost(from): Ghost<Self>, Ghost(dst): Ghost<Seq<u8>>) -> (r: Result<bool, Error>)
        requires *old(self) is Size, old(self).reached(from, src@, dst, *old(pos)), from.wf(),
        ensures
            r is Err ==> *self == *old(self),
            r is Ok ==> self.reached(from, src@, dst, *pos) && self.trailer_ahead(src@, *pos),
            r == Ok::<bool, Error>(false) ==> self.wf(),
            r is Ok ==> pos.index_out == old(pos).index_out,
            r == Ok::<bool, Error>(true) ==> pos.index_in > old(pos).index_in,
    {
        let ghost all = src@;
        let ghost p0 = pos.index_in as int;
        proof { assert(src.len() == src@.len()); }
        let src = &src[pos.index_in..];
        proof { assert(src@ =~= all.skip(p0)); }

        let i = match find_crlf(src) {
            Some(v) => v,
            None => return Ok(false),
        };

        const SANITY_CHECK: usize = 20;

        // Some sanity check for how long the chunk length is
        if i > SANITY_CHECK {
            return Err(Error::ChunkExpectedCrLf);
        }
        // [port, T3] `src.iter().take(100)` as the iterator of a prefix
        let maybe_meta = src[..src.len().min(100)].iter().position(|c: &u8| -> (e: bool) ensures e == (*c == b';') { *c == b';' });

        let len_end = maybe_meta.unwrap_or(SANITY_CHECK + 1).min(i);
        // [port, T9] `str::from_utf8(..)?.trim()` and `usize::from_str_radix(.., 16)`: one verified function
        // [fix F4]
        let len = parse_chunk_size(&src[..len_end])?;
        proof {
            let line = src@.take(i as int);
            assert(src@.take(len_end as int) =~= chunked::before_ext(line)) by {
                assert(maybe_meta is Some && maybe_meta.unwrap() < i ==> line[maybe_meta.unwrap() as int] == 0x3b);
                before_ext_at(line, len_end as int);
            }
        }

        pos.index_in += i + 2;
        *self = if len == 0 {
            Self::Ending
        } else {
            Self::Chunk(len)
        };
        proof {
            line_step(src@, i as int);
            size_step(src@.take(i + 2), i as int, len as nat);
            go_on(from.at(), all, dst, p0, pos.index_out as int, i + 2, At::Size, self.at());
        }

        Ok(true)
    }

    fn read_data(&mut self, src: &[u8], dst: &mut [u8], pos: &mut Pos, Ghost(from): Ghost<Self>) -> (r: Result<bool, Error>)
        requires *old(self) is Chunk, old(self).reached(from, src@, old(dst)@, *old(pos)), from.wf(),
        ensures
            r is Ok, self.reached(from, src@, dst@, *pos), self.wf(),
            dst@.len() == old(dst)@.len(),
            forall|j: int| pos.index_out <= j < dst@.len() ==> #[trigger] dst@[j] == old(dst)@[j],
            r == Ok::<bool, Error>(true) ==> pos.index_in > old(pos).index_in,
            pos.index_in >= old(pos).index_in, pos.index_out >= old(pos).index_out,
    {
        let ghost all = src@;
        let ghost d0 = dst@;
        let ghost (p0, q0) = (pos.index_in as int, pos.index_out as int);
        let ghost at0 = self.at();
        proof { assert(src.len() == src@.len()); }
        let src = &src[pos.index_in..];
        proof { assert(src@ =~= all.skip(p0)); }
        let ghost n0 = self->Chunk_0;
        proof { assert(dst.len() == dst@.len()); }
        // [port, T2] the tail of `dst` gets its own name, so that the proof can still speak of `dst`
        let tail = &mut dst[pos.index_out..];

        let left = match self {
            Self::Chunk(v) => v,
            _ => unreachable!(),
        };

        // Read the smallest amount of input/output or length left of chunk.
        let to_read = src.len().min(tail.len()).min(*left);

        tail[..to_read].copy_from_slice(&src[..to_read]);
        pos.index_in += to_read;
        pos.index_out += to_read;
        *left -= to_read;

        if *left == 0 {
            *self = Self::CrLf;
        }
        proof {
            assert(dst@.take(q0 + to_read) =~= d0.take(q0) + src@.take(to_read as int));
            data_on(from.at(), all, d0, dst@, p0, q0, to_read as int, n0 as nat);
        }

        Ok(to_read > 0)
    }

    fn expect_crlf(&mut self, src: &[u8], pos: &mut Pos, Ghost(from): Ghost<Self>, Ghost(dst): Ghost<Seq<u8>>) -> (r: Result<bool, Error>)
        requires *old(self) is CrLf, old(self).reached(from, src@, dst, *old(pos)), from.wf(),
        ensures
            r is Err ==> *self == *old(self),
            r is Ok ==> self.reached(from, src@, dst, *pos) && self.trailer_ahead(src@, *pos),
            r == Ok::<bool, Error>(false) ==> self.wf(),
            r is Ok ==> r == Ok::<bool, Error>(false),
            r is Ok ==> pos.index_out == old(pos).index_out,
    {
        let ghost all = src@;
        let ghost p0 = pos.index_in as int;
        proof { assert(src.len() == src@.len()); }
        let src = &src[pos.index_in..];
        proof { assert(src@ =~= all.skip(p0)); }

        let i = match find_crlf(src) {
            Some(v) => v,
            None => return Ok(false),
        };

        if i > 0 {
            return Err(Error::ChunkExpectedCrLf);
        }

        pos.index_in += 2;
        *self = Self::Size;
        proof {
            crlf_step(src@.take(2));
            go_on(from.at(), all, dst, p0, pos.index_out as int, 2, At::DataEnd, At::Size);
        }

        Ok(false)
    }

    fn trailer_or_ended(&mut self, src: &[u8], pos: &mut Pos, Ghost(from): Ghost<Self>, Ghost(dst): Ghost<Seq<u8>>) -> (r: Result<bool, Error>)
        requires *old(self) is Ending, old(self).reached(from, src@, dst, *old(pos)), from.wf(),
        ensures
            r is Err ==> *self == *old(self),
            r is Ok ==> self.reached(from, src@, dst, *pos) && self.trailer_ahead(src@, *pos),
            r == Ok::<bool, Error>(false) ==> self.wf(),
            r is Ok ==> pos.index_out == old(pos).index_out,
            r == Ok::<bool, Error>(true) ==> pos.index_in > old(pos).index_in
                || pos.index_in == old(pos).index_in && *self is Trailer,
    {
        let ghost all = src@;
        let ghost p0 = pos.index_in as int;
        proof { assert(src.len() == src@.len()); }
        let src = &src[pos.index_in..];
        proof { assert(src@ =~= all.skip(p0)); }

        let i = match find_crlf(src) {
            Some(v) => v,
            None => return Ok(false),
        };

        if i == 0 {
            pos.index_in += 2;
            *self = Self::Ended;
            proof {
                line_step(src@, 0);
                trailer_step(src@.take(2), 0);
                go_on(from.at(), all, dst, p0, pos.index_out as int, 2, At::Trailer, At::End);
            }
        } else {
            // Non-crlf before
            *self = Self::Trailer;
        }

        Ok(true)
    }

    fn trailer(&mut self, src: &[u8], pos: &mut Pos, Ghost(from): Ghost<Self>, Ghost(dst): Ghost<Seq<u8>>) -> (r: Result<bool, Error>)
        requires *old(self) is Trailer, old(self).trailer_ahead(src@, *old(pos)), old(self).reached(from, src@, dst, *old(pos)), from.wf(),
        ensures
            r is Err ==> *self == *old(self),
            r is Ok ==> self.reached(from, src@, dst, *pos) && self.trailer_ahead(src@, *pos),
            r == Ok::<bool, Error>(false) ==> self.wf(),
            r is Ok ==> pos.index_out == old(pos).index_out,
            r == Ok::<bool, Error>(true) ==> pos.index_in > old(pos).index_in,
    {
        let ghost all = src@;
        let ghost p0 = pos.index_in as int;
        proof { assert(src.len() == src@.len()); }
        let src = &src[pos.index_in..];
        proof { assert(src@ =~= all.skip(p0)); }

        let i = match find_crlf(src) {
            Some(v) => v,
            None => return Ok(false),
        };
        assert!(i > 0);

        // advance the trailer, and 2 for the crlf.
        pos.index_in += i + 2;
        *self = Self::Ending;
        proof {
            line_step(src@, i as int);
            trailer_step(src@.take(i + 2), i as int);
            go_on(from.at(), all, dst, p0, pos.index_out as int, i + 2, At::Trailer, At::Trailer);
        }

        Ok(true)
    }
}

/// [port, T9] [fix F4: undisclosed] `str::from_utf8(line)?.trim()` then `usize::from_str_radix(_, 16)`.
fn parse_chunk_size(line: &[u8]) -> (r: Result<usize, Error>)
    ensures r matches Ok(n) ==> chunked::all_hex(trim(line@)) && chunked::hex(trim(line@)) == n,
{
    let digits = trim_ows(line);
    if digits.len() == 0 {
        return Err(Error::ChunkLenNotANumber);
    }
    let mut len: usize = 0;
    let mut i: usize = 0;
    while i < digits.len()
        invariant
            i <= digits@.len(), digits@ == trim(line@),
            forall|j: int| 0 <= j < i ==> chunked::is_hex(#[trigger] digits@[j]),
            chunked::hex(digits@.take(i as int)) == len,
        decreases digits@.len() - i,
    {
        let b = digits[i];
        let d = match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            0x80..=0xff => return Err(Error::ChunkLenNotAscii),
            _ => return Err(Error::ChunkLenNotANumber),
        };
        let Some(high) = len.checked_mul(16) else { return Err(Error::ChunkLenNotANumber) };
        let Some(sum) = high.checked_add(d as usize) else { return Err(Error::ChunkLenNotANumber) };
        proof {
            let v = digits@.take(i + 1);
            assert(v.drop_last() =~= digits@.take(i as int));
            assert(v.last() == b);
            assert(chunked::hex_digit(b) == d);
        }
        len = sum;
        i += 1;
    }
    proof { assert(digits@.take(i as int) =~= digits@); }
    Ok(len)
}

// ---- one step of the coding ----

/// Chunk data moves both positions on by as many octets.
proof fn data_on(from: At, all: Seq<u8>, d0: Seq<u8>, d1: Seq<u8>, p: int, q: int, k: int, n: nat)
    requires
        0 <= p, 0 <= q <= d0.len(), 0 <= k <= n, 0 < n, p + k <= all.len(), q + k <= d1.len(),
        read(from, all.take(p)) == (Read { out: d0.take(q), pos: At::Data(n) }),
        d1.take(q + k) == d0.take(q) + all.skip(p).take(k),
    ensures
        read(from, all.take(p + k)) == (Read { out: d1.take(q + k), pos: if k == n { At::DataEnd } else { At::Data((n - k) as nat) } }),
{
    let step = all.skip(p).take(k);
    data_step(n, step);
    assert(all.take(p + k) =~= all.take(p) + step);
    chunked::read_append(from, all.take(p), step);
}

/// One more element read, with no content in it.
proof fn go_on(from: At, all: Seq<u8>, dst: Seq<u8>, p: int, q: int, k: int, now: At, next: At)
    requires
        0 <= p, 0 <= k, p + k <= all.len(), 0 <= q <= dst.len(), chunked::settled(from), chunked::settled(now),
        read(from, all.take(p)) == (Read { out: dst.take(q), pos: now }),
        read(now, all.skip(p).take(k)) == (Read { out: Seq::empty(), pos: next }),
    ensures read(from, all.take(p + k)) == (Read { out: dst.take(q), pos: next }),
{
    let step = all.skip(p).take(k);
    assert(all.take(p + k) =~= all.take(p) + step);
    chunked::read_append(from, all.take(p), step);
    assert(dst.take(q) + Seq::<u8>::empty() =~= dst.take(q));
}

proof fn before_ext_at(l: Seq<u8>, k: int)
    requires 0 <= k <= l.len(), forall|j: int| 0 <= j < k ==> #[trigger] l[j] != 0x3b, k == l.len() || l[k] == 0x3b,
    ensures chunked::before_ext(l) == l.take(k),
    decreases k,
{
    if l.len() == 0 { assert(l.take(k) =~= l); }
    else if k == 0 { assert(l.take(k) =~= Seq::empty()); }
    else {
        let r = l.drop_first();
        assert forall|j: int| 0 <= j < k - 1 implies #[trigger] r[j] != 0x3b by { assert(r[j] == l[j + 1]); }
        before_ext_at(r, k - 1);
        assert(l.take(k) =~= seq![l[0]] + r.take(k - 1));
    }
}

/// A line of `s` is a line of itself.
proof fn line_step(s: Seq<u8>, i: int)
    requires line_at(s, i),
    ensures line_at(s.take(i + 2), i), s.take(i + 2).take(i) == s.take(i), s.take(i + 2).skip(i + 2) == Seq::<u8>::empty(),
{
    let t = s.take(i + 2);
    assert(t[i] == s[i] && t[i + 1] == s[i + 1]);
    assert forall|j: int| 0 <= j < i implies !(#[trigger] t[j] == chunked::cr() && t[j + 1] == chunked::lf()) by {
        assert(t[j] == s[j] && t[j + 1] == s[j + 1]);
    }
    assert(t.take(i) =~= s.take(i));
    assert(t.skip(i + 2) =~= Seq::empty());
}

proof fn size_step(t: Seq<u8>, i: int, n: nat)
    requires line_at(t, i), t.len() == i + 2, t.skip(i + 2) == Seq::<u8>::empty(), chunked::size_of(t.take(i)) == Some(n),
    ensures read(At::Size, t) == (Read { out: Seq::empty(), pos: if n == 0 { At::Trailer } else { At::Data(n) } }),
{
    reveal_with_fuel(read, 2);
    chunked::line_unique(t, i);
}

proof fn trailer_step(t: Seq<u8>, i: int)
    requires line_at(t, i), t.len() == i + 2, t.skip(i + 2) == Seq::<u8>::empty(),
    ensures read(At::Trailer, t) == (Read { out: Seq::empty(), pos: if i == 0 { At::End } else { At::Trailer } }),
{
    reveal_with_fuel(read, 2);
    chunked::line_unique(t, i);
}

proof fn data_step(n: nat, t: Seq<u8>)
    requires n > 0, t.len() <= n,
    ensures read(At::Data(n), t) == (Read { out: t, pos: if t.len() == n { At::DataEnd } else { At::Data((n - t.len()) as nat) } }),
{
    reveal_with_fuel(read, 2);
    if t.len() == 0 { assert(t =~= Seq::empty()); }
    else if t.len() == n {
        assert(t.skip(n as int) =~= Seq::empty());
        assert(t.take(n as int) + Seq::<u8>::empty() =~= t);
    }
}

proof fn crlf_step(t: Seq<u8>)
    requires t.len() == 2, t[0] == chunked::cr(), t[1] == chunked::lf(),
    ensures read(At::DataEnd, t) == (Read { out: Seq::empty(), pos: At::Size }),
{
    reveal_with_fuel(read, 2);
    assert(t.skip(2) =~= Seq::empty());
}

} // verus!
