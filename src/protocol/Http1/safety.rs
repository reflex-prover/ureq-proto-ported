//! What every run of the model guarantees, over the raw `init` and `next`.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::is_behavior;
use super::*;
use super::chunked::{self, Chunk, decode};

verus! {

pub open spec fn heads_bytes(hs: Seq<Received>) -> Bytes
    decreases hs.len(),
{
    if hs.len() == 0 { Seq::empty() } else { heads_bytes(hs.drop_last()) + hs.last().bytes }
}

/// Clause 1. The octets taken are the interim heads, the final head and the octets of its body, in that order
/// and with nothing between; the caller's content is what the framing of the final response makes of the last.
pub open spec fn exact(g: Grammar, s: State) -> bool {
    &&& s.taken == heads_bytes(s.interims) + (match s.last { Some(m) => m.bytes, None => Seq::empty() }) + s.raw
    &&& s.last is None ==> s.raw.len() == 0
    &&& s.body == content_of(s.framing, s.raw)
    &&& within(s.framing, s.raw)
    &&& s.cut ==> s.last is Some
    &&& s.last matches Some(m) ==> if s.cut {
        cut_ok(g, m.bytes, m.head) && s.framing is Empty
    } else {
        (g.head)(m.bytes) == Some(m.head)
            && (s.req matches Some(r) && framed(r.method, s.forced, m.head, s.framing))
    }
}

/// Clause 2. A 1xx other than 101 is never the final response, nothing but such a 1xx is dropped, and none ends the
/// request.
pub open spec fn interims_dropped(g: Grammar, s: State) -> bool {
    &&& forall|i: int| 0 <= i < s.interims.len() ==>
        interim((#[trigger] s.interims[i]).head.status) && (g.head)(s.interims[i].bytes) == Some(s.interims[i].head)
    &&& s.last matches Some(m) ==> !interim(m.head.status)
    &&& s.over is Some ==> s.last is Some
    &&& s.refusal matches Some(m) ==> declined(g, m)
}

/// Clauses 3 and 4. A connection reported reusable is one section 9.3 lets persist, with both messages complete.
/// In particular it was not upgraded, is no tunnel, and its response was not delimited by the close.
pub open spec fn reported_rightly(s: State) -> bool {
    s.over == Some(true) ==> {
        &&& reusable(s)
        &&& request_complete(s)
        &&& !(s.framing is UntilClose)
        &&& s.last matches Some(m) && m.head.status != 101
        &&& s.req matches Some(r) && s.last matches Some(m) && !tunnel(r.method, m.head.status)
    }
}

pub open spec fn safe(g: Grammar, s: State) -> bool {
    &&& exact(g, s)
    &&& interims_dropped(g, s)
    &&& reported_rightly(s)
    &&& s.sent ==> request_complete(s)
    &&& s.req is None ==> s.last is None && s.out.len() == 0 && s.direct == 0
    &&& s.over is Some ==> s.last is Some
    &&& s.last is Some ==> done_sending(s)
    &&& s.out.len() + s.direct > 0 ==> request_within(s)
}

pub proof fn safe_step(g: Grammar, s: State, e: Event)
    requires safe(g, s), can(g, s, e),
    ensures safe(g, advance(s, e)),
{
    let t = advance(s, e);
    match e {
        Event::Interim(b, h) => {
            assert(t.interims.drop_last() =~= s.interims);
            assert(t.taken =~= heads_bytes(t.interims) + Seq::<u8>::empty() + t.raw);
            assert forall|i: int| 0 <= i < t.interims.len() implies
                interim((#[trigger] t.interims[i]).head.status) && (g.head)(t.interims[i].bytes) == Some(t.interims[i].head) by {
                if i < s.interims.len() { assert(t.interims[i] == s.interims[i]); }
            }
        },
        Event::Final(b, h, f) => {
            assert(t.taken =~= heads_bytes(t.interims) + b + t.raw);
            empty_body(f, t.raw);
            assert(s.body =~= Seq::empty()) by { empty_body(s.framing, s.raw); }
        },
        Event::Cut(b, h) => {
            assert(t.taken =~= heads_bytes(t.interims) + b + t.raw);
            assert(redirection(h.status));
            empty_body(Framing::Empty, t.raw);
            assert(s.body =~= Seq::empty()) by { empty_body(s.framing, s.raw); }
        },
        Event::Body(b) => {
            assert(t.taken =~= heads_bytes(t.interims) + s.last.unwrap().bytes + t.raw);
        },
        Event::Request(r) => {},
        Event::Sent => { assert(request_complete(t)) by { same_request(s, t); } },
        Event::Over(reuse) => { if s.sent { same_request(s, t); } },
        Event::Refuse(..) | Event::Force => { if s.sent { same_request(s, t); } },
        Event::Write(_) | Event::Direct(_) => {},
    }
    if s.sent { same_request(s, t); }
}

proof fn same_request(s: State, t: State)
    requires request_complete(s), t.req == s.req, t.out == s.out, t.direct == s.direct,
    ensures request_complete(t),
{
}

proof fn empty_body(f: Framing, raw: Bytes)
    requires raw.len() == 0,
    ensures content_of(f, raw) == Seq::<u8>::empty(), within(f, raw),
{
    assert(content_of(f, raw) =~= Seq::<u8>::empty());
}

pub proof fn safe_initial(g: Grammar)
    ensures safe(g, initial()),
{
    empty_body(Framing::Empty, Seq::empty());
    assert(initial().taken =~= heads_bytes(initial().interims) + Seq::<u8>::empty() + initial().raw);
}

/// Every state of every behavior is safe.
pub proof fn theorem_safe(g: Grammar, t: Seq<State>)
    requires is_behavior::<P>(t, g),
    ensures forall|i: int| 0 <= i < t.len() ==> safe(g, #[trigger] t[i]),
    decreases t.len(),
{
    if t.len() == 1 { safe_initial(g); } else {
        let p = t.drop_last();
        assert(is_behavior::<P>(p, g)) by {
            assert(p[0] == t[0]);
            assert forall|i: int| 0 <= i < p.len() - 1 implies
                P::next(#[trigger] p[i], p[i + 1], g) by {
                assert(t[i] == p[i] && t[i + 1] == p[i + 1]);
            }
        }
        theorem_safe(g, p);
        let n = t.len() - 2;
        let e = choose|e: Event| can(g, t[n], e) && t[n + 1] == #[trigger] advance(t[n], e);
        assert(p[n] == t[n]);
        safe_step(g, t[n], e);
        assert forall|i: int| 0 <= i < t.len() implies safe(g, #[trigger] t[i]) by {
            if i < p.len() { assert(p[i] == t[i]); }
        }
    }
}

/// A connection reported reusable stands at the end of the response: every octet taken belongs to a head or to
/// a complete body, so the next octet belongs to the next response.
pub proof fn reusable_is_clean(g: Grammar, s: State)
    requires safe(g, s), s.over == Some(true),
    ensures
        s.taken == heads_bytes(s.interims) + s.last.unwrap().bytes + s.raw,
        match s.framing {
            Framing::Empty => s.raw.len() == 0,
            Framing::Length(n) => s.raw.len() == n && s.body == s.raw,
            Framing::Chunked => exists|cs: Seq<Chunk>, l: Bytes, ts: Seq<Bytes>|
                chunked::is_body(s.raw, cs, l, ts) && s.body == chunked::content(cs),
            Framing::UntilClose => false,
        },
{
    if s.framing is Chunked {
        let (cs, l, ts) = chunked::complete_is_grammar(s.raw);
        assert(chunked::is_body(s.raw, cs, l, ts) && s.body == chunked::content(cs));
    }
}

} // verus!
