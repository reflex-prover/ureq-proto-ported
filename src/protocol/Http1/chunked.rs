//! The chunked transfer coding, RFC 9112 section 7.1, read left to right:
//!
//!     chunked-body = *chunk last-chunk trailer-section CRLF
//!     chunk        = chunk-size [ chunk-ext ] CRLF chunk-data CRLF
//!     last-chunk   = 1*("0") [ chunk-ext ] CRLF
//!
//! `decode` says what a prefix of a chunked body means: the content it carries and where in the grammar it stops.
use vstd::prelude::*;
use super::fields::{Bytes, is_ows, trim};

verus! {

/// Where in the grammar a prefix ends.
pub enum Pos {
    /// Before a chunk or the last chunk.
    Size,
    /// Inside chunk-data, with this many octets to come.
    Data(nat),
    /// After chunk-data, before its CRLF.
    DataEnd,
    /// After the last chunk: before a trailer field or the final CRLF.
    Trailer,
    /// The coding is complete.
    End,
    /// Inside a line or a CRLF.
    Within,
    /// Not a chunked body.
    Bad,
}

pub open spec fn cr() -> u8 { 0x0d }
pub open spec fn lf() -> u8 { 0x0a }
pub open spec fn crlf() -> Bytes { seq![0x0du8, 0x0a] }

/// The first CRLF starts here.
pub open spec fn line_at(s: Bytes, i: int) -> bool {
    &&& 0 <= i && i + 1 < s.len() && s[i] == cr() && s[i + 1] == lf()
    &&& forall|j: int| 0 <= j < i ==> !(#[trigger] s[j] == cr() && s[j + 1] == lf())
}

pub open spec fn has_line(s: Bytes) -> bool { exists|i: int| line_at(s, i) }
pub open spec fn line_len(s: Bytes) -> int { choose|i: int| line_at(s, i) }

pub proof fn line_unique(s: Bytes, i: int)
    requires line_at(s, i),
    ensures has_line(s), line_len(s) == i,
{
    let k = line_len(s);
    if k < i { assert(s[k] == cr()); } else if i < k { assert(s[i] == cr()); }
}

// ---- chunk-size ----

pub open spec fn is_hex(b: u8) -> bool {
    0x30 <= b <= 0x39 || 0x41 <= b <= 0x46 || 0x61 <= b <= 0x66
}

pub open spec fn hex_digit(b: u8) -> nat {
    if 0x30 <= b <= 0x39 { (b - 0x30) as nat }
    else if 0x41 <= b <= 0x46 { (b - 0x41 + 10) as nat }
    else { (b - 0x61 + 10) as nat }
}

pub open spec fn hex(v: Bytes) -> nat
    decreases v.len(),
{
    if v.len() == 0 { 0 } else { hex(v.drop_last()) * 16 + hex_digit(v.last()) }
}

/// The part of the line before chunk-ext: everything before the first semicolon.
pub open spec fn before_ext(line: Bytes) -> Bytes
    decreases line.len(),
{
    if line.len() == 0 { line }
    else if line[0] == 0x3b { Seq::empty() }
    else { seq![line[0]] + before_ext(line.drop_first()) }
}

pub open spec fn all_hex(v: Bytes) -> bool {
    v.len() > 0 && forall|i: int| 0 <= i < v.len() ==> is_hex(#[trigger] v[i])
}

/// chunk-size = 1*HEXDIG. Whitespace around it is removed (RFC 9110 section 5.6.3, BWS). An extension is
/// ignored whatever it holds ("A recipient MUST ignore unrecognized chunk extensions").
pub open spec fn size_of(line: Bytes) -> Option<nat> {
    let v = trim(before_ext(line));
    if all_hex(v) { Some(hex(v)) } else { None }
}

// ---- the coding ----

pub struct Read {
    pub out: Bytes,
    pub pos: Pos,
}

/// Read `s` from a position of the grammar.
pub open spec fn read(p: Pos, s: Bytes) -> Read
    decreases s.len(),
{
    if s.len() == 0 { Read { out: Seq::empty(), pos: p } } else {
        match p {
            Pos::Size => if !has_line(s) || !line_at(s, line_len(s)) { Read { out: Seq::empty(), pos: Pos::Within } } else {
                let i = line_len(s);
                match size_of(s.take(i)) {
                    None => Read { out: Seq::empty(), pos: Pos::Bad },
                    Some(n) => if n == 0 { read(Pos::Trailer, s.skip(i + 2)) } else { read(Pos::Data(n), s.skip(i + 2)) },
                }
            },
            Pos::Data(n) => if n == 0 { Read { out: Seq::empty(), pos: Pos::Bad } }
                else if s.len() < n { Read { out: s, pos: Pos::Data((n - s.len()) as nat) } }
                else {
                    let r = read(Pos::DataEnd, s.skip(n as int));
                    Read { out: s.take(n as int) + r.out, pos: r.pos }
                },
            Pos::DataEnd => if s.len() >= 2 && s[0] == cr() && s[1] == lf() { read(Pos::Size, s.skip(2)) }
                else if s.len() == 1 && s[0] == cr() { Read { out: Seq::empty(), pos: Pos::Within } }
                else { Read { out: Seq::empty(), pos: Pos::Bad } },
            // A trailer field is any line that is not empty; the empty line ends the body.
            Pos::Trailer => if !has_line(s) || !line_at(s, line_len(s)) { Read { out: Seq::empty(), pos: Pos::Within } } else {
                let i = line_len(s);
                if i == 0 { read(Pos::End, s.skip(2)) } else { read(Pos::Trailer, s.skip(i + 2)) }
            },
            // Octets after the end are not part of this body.
            Pos::End => Read { out: Seq::empty(), pos: Pos::Bad },
            Pos::Within | Pos::Bad => Read { out: Seq::empty(), pos: Pos::Bad },
        }
    }
}

pub open spec fn decode(raw: Bytes) -> Read { read(Pos::Size, raw) }

/// A position between two elements of the grammar, from which reading can go on.
pub open spec fn settled(p: Pos) -> bool { !(p is Within) && !(p is Bad) && !(p matches Pos::Data(n) && n == 0) }

/// The first line of `a` is the first line of `a + b`.
proof fn line_append(a: Bytes, b: Bytes)
    requires has_line(a),
    ensures has_line(a + b), line_len(a + b) == line_len(a), line_at(a, line_len(a)), line_at(a + b, line_len(a)),
{
    let i = line_len(a);
    let s = a + b;
    assert(line_at(a, i));
    assert(line_at(s, i)) by {
        assert(s[i] == a[i] && s[i + 1] == a[i + 1]);
        assert forall|j: int| 0 <= j < i implies !(#[trigger] s[j] == cr() && s[j + 1] == lf()) by {
            assert(s[j] == a[j] && s[j + 1] == a[j + 1]);
        }
    }
    line_unique(s, i);
}

/// Reading `a` and then `b` is reading both, whenever `a` ends between two elements.
pub proof fn read_append(p: Pos, a: Bytes, b: Bytes)
    requires settled(p), settled(read(p, a).pos),
    ensures
        read(p, a + b).out == read(p, a).out + read(read(p, a).pos, b).out,
        read(p, a + b).pos == read(read(p, a).pos, b).pos,
    decreases a.len(),
{
    let s = a + b;
    if a.len() == 0 {
        assert(s =~= b);
        assert(read(p, a).out + read(p, b).out =~= read(p, b).out);
    } else if b.len() == 0 {
        assert(s =~= a);
        let q = read(p, a).pos;
        assert(read(q, b).out =~= Seq::empty());
        assert(read(p, a).out + read(q, b).out =~= read(p, a).out);
    } else {
        match p {
            Pos::Size => {
                line_append(a, b);
                let i = line_len(a);
                assert(s.take(i) =~= a.take(i));
                assert(s.skip(i + 2) =~= a.skip(i + 2) + b);
                let n = size_of(a.take(i)).unwrap();
                read_append(if n == 0 { Pos::Trailer } else { Pos::Data(n) }, a.skip(i + 2), b);
            },
            Pos::Data(n) => {
                if a.len() < n {
                    let m = (n - a.len()) as nat;
                    if s.len() < n {
                        assert(read(p, s).out =~= a + b);
                    } else {
                        assert(s.take(n as int) =~= a + b.take(m as int));
                        assert(s.skip(n as int) =~= b.skip(m as int));
                        let r = read(Pos::DataEnd, b.skip(m as int));
                        assert(read(Pos::Data(m), b).out == b.take(m as int) + r.out);
                        assert(a + b.take(m as int) + r.out =~= a + (b.take(m as int) + r.out));
                    }
                } else {
                    assert(s.take(n as int) =~= a.take(n as int));
                    assert(s.skip(n as int) =~= a.skip(n as int) + b);
                    read_append(Pos::DataEnd, a.skip(n as int), b);
                    let q = read(Pos::DataEnd, a.skip(n as int));
                    assert(a.take(n as int) + (q.out + read(q.pos, b).out) =~= a.take(n as int) + q.out + read(q.pos, b).out);
                }
            },
            Pos::DataEnd => {
                assert(a.len() >= 2 && s[0] == a[0] && s[1] == a[1]);
                assert(s.skip(2) =~= a.skip(2) + b);
                read_append(Pos::Size, a.skip(2), b);
            },
            Pos::Trailer => {
                line_append(a, b);
                let i = line_len(a);
                assert(s.skip(i + 2) =~= a.skip(i + 2) + b);
                if i == 0 { read_append(Pos::End, a.skip(2), b); } else { read_append(Pos::Trailer, a.skip(i + 2), b); }
            },
            _ => {},
        }
    }
}

// ---- the grammar, written out: what `decode` accepts and gives back ----

pub struct Chunk {
    /// chunk-size and chunk-ext, without the CRLF.
    pub line: Bytes,
    pub data: Bytes,
}

pub open spec fn plain_line(l: Bytes) -> bool { line_at(l + crlf(), l.len() as int) }

pub open spec fn chunk_ok(c: Chunk) -> bool {
    c.data.len() > 0 && plain_line(c.line) && size_of(c.line) == Some(c.data.len())
}

pub open spec fn chunk_bytes(c: Chunk) -> Bytes { c.line + crlf() + c.data + crlf() }

pub open spec fn chunks_bytes(cs: Seq<Chunk>) -> Bytes
    decreases cs.len(),
{
    if cs.len() == 0 { Seq::empty() } else { chunk_bytes(cs[0]) + chunks_bytes(cs.drop_first()) }
}

pub open spec fn content(cs: Seq<Chunk>) -> Bytes
    decreases cs.len(),
{
    if cs.len() == 0 { Seq::empty() } else { cs[0].data + content(cs.drop_first()) }
}

pub open spec fn trailer_bytes(ts: Seq<Bytes>) -> Bytes
    decreases ts.len(),
{
    if ts.len() == 0 { Seq::empty() } else { ts[0] + crlf() + trailer_bytes(ts.drop_first()) }
}

/// `raw` is `*chunk last-chunk trailer-section CRLF` with these parts.
pub open spec fn is_body(raw: Bytes, cs: Seq<Chunk>, last: Bytes, ts: Seq<Bytes>) -> bool {
    &&& forall|i: int| 0 <= i < cs.len() ==> chunk_ok(#[trigger] cs[i])
    &&& plain_line(last) && size_of(last) == Some(0nat)
    &&& forall|i: int| 0 <= i < ts.len() ==> plain_line(#[trigger] ts[i]) && ts[i].len() > 0
    &&& raw == chunks_bytes(cs) + (last + crlf()) + trailer_bytes(ts) + crlf()
}

proof fn one_line(l: Bytes)
    requires plain_line(l),
    ensures has_line(l + crlf()), line_len(l + crlf()) == l.len(), (l + crlf()).take(l.len() as int) == l,
        (l + crlf()).skip(l.len() as int + 2) == Seq::<u8>::empty(),
{
    line_unique(l + crlf(), l.len() as int);
    assert((l + crlf()).take(l.len() as int) =~= l);
    assert((l + crlf()).skip(l.len() as int + 2) =~= Seq::<u8>::empty());
}

pub proof fn read_chunk(c: Chunk)
    requires chunk_ok(c),
    ensures read(Pos::Size, chunk_bytes(c)) == (Read { out: c.data, pos: Pos::Size }),
{
    reveal_with_fuel(read, 4);
    let head = c.line + crlf();
    one_line(c.line);
    let n = c.data.len();
    assert(read(Pos::Size, head) == read(Pos::Data(n), Seq::empty()));
    assert(read(Pos::Data(n), c.data + crlf()) == (Read { out: c.data, pos: Pos::Size })) by {
        let s = c.data + crlf();
        assert(s.take(n as int) =~= c.data);
        assert(s.skip(n as int) =~= crlf());
        assert(crlf().skip(2) =~= Seq::empty());
        assert(read(Pos::Size, crlf().skip(2)) == (Read { out: Seq::empty(), pos: Pos::Size }));
        assert(c.data + Seq::<u8>::empty() =~= c.data);
    }
    read_append(Pos::Size, head, c.data + crlf());
    assert(chunk_bytes(c) =~= head + (c.data + crlf()));
    assert(Seq::<u8>::empty() + c.data =~= c.data);
}

pub proof fn read_chunks(cs: Seq<Chunk>)
    requires forall|i: int| 0 <= i < cs.len() ==> chunk_ok(#[trigger] cs[i]),
    ensures read(Pos::Size, chunks_bytes(cs)) == (Read { out: content(cs), pos: Pos::Size }),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let r = cs.drop_first();
        assert forall|i: int| 0 <= i < r.len() implies chunk_ok(#[trigger] r[i]) by { assert(r[i] == cs[i + 1]); }
        read_chunk(cs[0]);
        read_chunks(r);
        read_append(Pos::Size, chunk_bytes(cs[0]), chunks_bytes(r));
    }
}

proof fn read_trailer(ts: Seq<Bytes>)
    requires forall|i: int| 0 <= i < ts.len() ==> plain_line(#[trigger] ts[i]) && ts[i].len() > 0,
    ensures read(Pos::Trailer, trailer_bytes(ts)) == (Read { out: Seq::empty(), pos: Pos::Trailer }),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let r = ts.drop_first();
        assert forall|i: int| 0 <= i < r.len() implies plain_line(#[trigger] r[i]) && r[i].len() > 0 by { assert(r[i] == ts[i + 1]); }
        one_line(ts[0]);
        read_trailer(r);
        let h = ts[0] + crlf();
        assert(read(Pos::Trailer, h) == read(Pos::Trailer, Seq::empty()));
        read_append(Pos::Trailer, h, trailer_bytes(r));
        assert(Seq::<u8>::empty() + Seq::<u8>::empty() =~= Seq::<u8>::empty());
    }
}

/// Every body the grammar generates decodes to the data of its chunks, and is complete.
pub proof fn decodes_grammar(raw: Bytes, cs: Seq<Chunk>, last: Bytes, ts: Seq<Bytes>)
    requires is_body(raw, cs, last, ts),
    ensures decode(raw) == (Read { out: content(cs), pos: Pos::End }),
{
    reveal_with_fuel(read, 4);
    let e = Seq::<u8>::empty();
    read_chunks(cs);
    one_line(last);
    let l = last + crlf();
    assert(read(Pos::Size, l) == read(Pos::Trailer, e));
    read_append(Pos::Size, chunks_bytes(cs), l);
    assert(content(cs) + e =~= content(cs));
    read_trailer(ts);
    let a = chunks_bytes(cs) + l;
    read_append(Pos::Size, a, trailer_bytes(ts));
    let b = a + trailer_bytes(ts);
    assert(read(Pos::Trailer, crlf()) == (Read { out: e, pos: Pos::End })) by {
        assert(line_at(crlf(), 0));
        line_unique(crlf(), 0);
        assert(crlf().skip(2) =~= e);
    }
    read_append(Pos::Size, b, crlf());
}

proof fn end_is_empty(s: Bytes)
    requires read(Pos::End, s).pos is End,
    ensures s.len() == 0,
{
}

proof fn last_step(s: Bytes, i: int)
    requires line_at(s, i), size_of(s.take(i)) is Some,
    ensures
        size_of(s.take(i)) == Some(0nat) ==> read(Pos::Size, s) == read(Pos::Trailer, s.skip(i + 2)),
        size_of(s.take(i)) != Some(0nat) ==> read(Pos::Size, s) == read(Pos::Data(size_of(s.take(i)).unwrap()), s.skip(i + 2)),
{
    line_unique(s, i);
}

proof fn data_step(n: nat, s: Bytes)
    requires n > 0, read(Pos::Data(n), s).pos is End,
    ensures
        s.len() >= n + 2, s[n as int] == cr(), s[n as int + 1] == lf(),
        read(Pos::Size, s.skip(n as int + 2)).pos is End,
        read(Pos::Data(n), s).out == s.take(n as int) + read(Pos::Size, s.skip(n as int + 2)).out,
{
    assert(s.len() >= n);
    let a = s.skip(n as int);
    assert(read(Pos::DataEnd, a).pos is End);
    assert(a.len() >= 2 && a[0] == s[n as int] && a[1] == s[n as int + 1]);
    assert(a.skip(2) =~= s.skip(n as int + 2));
}

proof fn line_of(s: Bytes, i: int)
    requires line_at(s, i),
    ensures plain_line(s.take(i)), s == s.take(i) + crlf() + s.skip(i + 2),
{
    let l = s.take(i) + crlf();
    assert forall|j: int| 0 <= j < i implies !(#[trigger] l[j] == cr() && l[j + 1] == lf()) by {
        assert(l[j] == s[j] && l[j + 1] == s[j + 1]);
    }
    assert(s =~= s.take(i) + crlf() + s.skip(i + 2));
}

proof fn assoc(a: Bytes, x: Bytes, l: Bytes, y: Bytes, z: Bytes)
    ensures a + (x + l + y + z) == (a + x) + l + y + z,
{
    assert(a + (x + l + y + z) =~= (a + x) + l + y + z);
}

proof fn whole(line: Bytes, data: Bytes, more: Bytes, raw: Bytes, rest: Bytes)
    requires
        raw == line + crlf() + rest, rest.len() >= data.len() + 2,
        data == rest.take(data.len() as int), more == rest.skip(data.len() as int + 2),
        rest[data.len() as int] == cr(), rest[data.len() as int + 1] == lf(),
    ensures raw == chunk_bytes(Chunk { line, data }) + more,
{
    assert(rest =~= data + crlf() + more);
    assert(raw =~= line + crlf() + data + crlf() + more);
}

/// A complete body begins with a chunk-size line.
proof fn first_line(raw: Bytes) -> (i: int)
    requires decode(raw).pos is End,
    ensures line_at(raw, i), size_of(raw.take(i)) is Some,
{
    line_len(raw)
}

/// And only those: a complete body is `*chunk last-chunk trailer-section CRLF`, and its content is the data of
/// its chunks.
pub proof fn complete_is_grammar(raw: Bytes) -> (r: (Seq<Chunk>, Bytes, Seq<Bytes>))
    requires decode(raw).pos is End,
    ensures is_body(raw, r.0, r.1, r.2), decode(raw).out == content(r.0),
    decreases raw.len(),
{
    hide(read);
    let i = first_line(raw);
    let line = raw.take(i);
    let rest = raw.skip(i + 2);
    line_of(raw, i);
    last_step(raw, i);
    let n = size_of(line).unwrap();
    if n == 0 {
        let ts = complete_trailer(rest);
        let cs = Seq::<Chunk>::empty();
        let t = trailer_bytes(ts);
        assert(raw =~= chunks_bytes(cs) + (line + crlf()) + t + crlf());
        (cs, line, ts)
    } else {
        data_step(n, rest);
        let data = rest.take(n as int);
        let more = rest.skip(n as int + 2);
        let (cs, last, ts) = complete_is_grammar(more);
        let c = Chunk { line, data };
        let all = seq![c] + cs;
        assert(all.drop_first() =~= cs);
        assert forall|k: int| 0 <= k < all.len() implies chunk_ok(#[trigger] all[k]) by {
            if k > 0 { assert(all[k] == cs[k - 1]); }
        }
        assert(chunks_bytes(all) == chunk_bytes(c) + chunks_bytes(cs));
        assert(content(all) == data + content(cs));
        whole(line, data, more, raw, rest);
        assoc(chunk_bytes(c), chunks_bytes(cs), last + crlf(), trailer_bytes(ts), crlf());
        (all, last, ts)
    }
}

proof fn complete_trailer(s: Bytes) -> (ts: Seq<Bytes>)
    requires read(Pos::Trailer, s).pos is End,
    ensures
        read(Pos::Trailer, s).out == Seq::<u8>::empty(),
        forall|i: int| 0 <= i < ts.len() ==> plain_line(#[trigger] ts[i]) && ts[i].len() > 0,
        s == trailer_bytes(ts) + crlf(),
    decreases s.len(),
{
    let i = line_len(s);
    assert(line_at(s, i));
    let rest = s.skip(i + 2);
    line_of(s, i);
    if i == 0 {
        end_is_empty(rest);
        let ts = Seq::<Bytes>::empty();
        assert(s =~= trailer_bytes(ts) + crlf());
        ts
    } else {
        let line = s.take(i);
        let r = complete_trailer(rest);
        let ts = seq![line] + r;
        assert(ts.drop_first() =~= r);
        assert forall|k: int| 0 <= k < ts.len() implies plain_line(#[trigger] ts[k]) && ts[k].len() > 0 by {
            if k > 0 { assert(ts[k] == r[k - 1]); }
        }
        let y = trailer_bytes(r);
        assert(trailer_bytes(ts) == line + crlf() + y);
        assert(line + crlf() + (y + crlf()) =~= line + crlf() + y + crlf());
        ts
    }
}

} // verus!
