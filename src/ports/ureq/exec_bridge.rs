//! The whole client, run: any request, any octets from the server arriving in any pieces, and any sequence of calls
//! the caller may make. The one obligation on the environment is what httparse returns (`HeadParser`).
use vstd::prelude::*;
use crate::protocol::ghost_log_core::*;
use crate::protocol::Http1::{*, fields::{self, Bytes, Fields, Name}, chunked, framing::{Framing, Head, Req}};
use crate::protocol::Http1::safety::*;
use super::body::BodyMode;
use super::client::{*, state::*};
use super::client::redirect::{carried, follows, trusts};
use super::client::amended::{self, added, append, completes, lines_ok, plain, AmendedRequest};
use super::coupling::{rx, tx, Journal};
use super::error::Error;
use super::http::{fields as view_of, name_of, reserved, HeaderName, HeaderValue, Line, Request, Response, Uri};
use super::parser::{grammar, lift, named, raw_lines, HeadParser, Parsed, RawHead};

verus! {

/// One thing the caller does. A size is how many of the server's octets are there, or how much room the output has.
/// A call the client's state does not offer is skipped, as is `Proceed` before `can_proceed`.
pub enum Op {
    WriteHead { room: usize },
    Await100 { there: usize },
    WriteBody { input: Vec<u8>, room: usize },
    Direct { amount: usize },
    ForceBody,
    Response { there: usize, allow_cut: bool },
    StopAtChunks(bool),
    Read { there: usize, room: usize },
    Proceed,
    Follow(RedirectAuthHeaders),
}

/// One connection's part: what the caller sets up, all the server will send, and what the caller then does.
pub struct Exchange {
    pub extra: Vec<Line>,
    pub allow_non_standard_methods: bool,
    pub absolute_form: bool,
    pub force_send_body: bool,
    pub stream: Vec<u8>,
    pub ops: Vec<Op>,
}

/// The call, in whichever state it is. `Broken`: reading the body failed, and the caller stops.
pub enum Stage {
    SendRequest(Call<SendRequest>),
    Await100(Call<Await100>),
    SendBody(Call<SendBody>),
    RecvResponse(Call<RecvResponse>),
    RecvBody(Call<RecvBody>),
    Redirect(Call<Redirect>),
    Cleanup(Call<Cleanup>),
    Broken(Call<RecvBody>),
}

impl Stage {
    pub open spec fn inner(self) -> Inner {
        match self {
            Stage::SendRequest(c) => c.inner,
            Stage::Await100(c) => c.inner,
            Stage::SendBody(c) => c.inner,
            Stage::RecvResponse(c) => c.inner,
            Stage::RecvBody(c) => c.inner,
            Stage::Redirect(c) => c.inner,
            Stage::Cleanup(c) => c.inner,
            Stage::Broken(c) => c.inner,
        }
    }

    pub open spec fn holds(self) -> bool {
        match self {
            Stage::SendRequest(c) => c.inner.state_match(At::SendRequest),
            Stage::Await100(c) => c.inner.state_match(At::Await100),
            Stage::SendBody(c) => c.inner.state_match(At::SendBody),
            Stage::RecvResponse(c) => c.inner.state_match(At::RecvResponse),
            Stage::RecvBody(c) => c.inner.state_match(At::RecvBody),
            Stage::Redirect(c) => c.inner.state_match(At::Over),
            Stage::Cleanup(c) => c.inner.state_match(At::Over),
            Stage::Broken(c) => c.inner.journal.inv(),
        }
    }
}

/// What crossed the client's boundary in one exchange, as the caller holds it.
pub struct Outcome {
    /// The octets of the stream reported used, from its start.
    pub used: usize,
    /// The octets of the request body written, and how many the caller sent itself, call by call.
    pub body_out: Vec<u8>,
    pub direct: Vec<usize>,
    pub response: Option<Response>,
    pub content: Vec<u8>,
    /// `!must_close_connection()`, once the exchange is over.
    pub reuse: Option<bool>,
    /// The caller called `force_recv_body`; the call that gave the response allowed a head cut short.
    pub forced: bool,
    pub cut_allowed: bool,
    /// Where the octets began that the last call to await a 100 was offered, and how many they were.
    pub awaited: (usize, usize),
    /// The same of the call that gave the response.
    pub answered: (usize, usize),
}

pub open spec fn total(v: Seq<usize>) -> nat
    decreases v.len(),
{
    if v.len() == 0 { 0 } else { total(v.drop_last()) + v.last() as nat }
}

/// The request is the caller's: its method, version and lines, with exactly the lines the client is to add: a Host, the
/// coding of the body, and the credentials of the target, each only if the caller gave none.
pub open spec fn asks(r: Req, q: Request, extra: Seq<Line>) -> bool {
    exists|own: Seq<Line>, chunked: bool| {
        &&& view_of(extra + own + q.headers.0@) == r.fields
        &&& #[trigger] plain(own) == #[trigger] added(q, extra + q.headers.0@, chunked)
        &&& r.method == q.method@ && r.version == q.version@
    }
}

/// `b` is the start of what the caller offered when it last awaited a 100.
pub open spec fn offered(b: Bytes, o: Outcome, stream: Bytes) -> bool {
    &&& o.awaited.0 + o.awaited.1 <= stream.len()
    &&& b.len() <= o.awaited.1 && b == stream.subrange(o.awaited.0 as int, o.awaited.0 + b.len())
}

/// A head cut short is all of what the caller offered when it was given the response.
pub open spec fn all_offered(b: Bytes, o: Outcome, stream: Bytes) -> bool {
    &&& o.answered.0 + o.answered.1 <= stream.len()
    &&& b == stream.subrange(o.answered.0 as int, o.answered.0 + o.answered.1)
}

/// The log's state and the caller's results are the same thing.
pub open spec fn agrees(s: State, o: Outcome, stream: Bytes, q: Request, extra: Seq<Line>) -> bool {
    &&& o.used <= stream.len() && s.taken == stream.take(o.used as int)
    &&& s.out == o.body_out@ && s.direct == total(o.direct@)
    &&& match s.last { Some(m) => o.response matches Some(r) && r@ == m.head, None => o.response is None }
    &&& s.body == o.content@
    &&& s.over == o.reuse
    &&& s.forced == o.forced && (s.cut ==> o.cut_allowed && s.last is Some && all_offered(s.last.unwrap().bytes, o, stream))
    &&& s.refusal matches Some(m) ==> offered(m.bytes, o, stream)
    &&& s.req matches Some(r) ==> asks(r, q, extra)
}

/// A body was forced, or a head cut short allowed, only by a call of the caller's that asks for it.
/// The octets of a cut head are all that call was offered.
pub open spec fn asked_for(o: Outcome, ops: Seq<Op>, stream: Bytes) -> bool {
    &&& o.forced ==> exists|i: int| 0 <= i < ops.len() && #[trigger] ops[i] is ForceBody
    &&& o.cut_allowed ==> exists|i: int| 0 <= i < ops.len() && allows_cut(#[trigger] ops[i], o, stream)
}

pub open spec fn allows_cut(op: Op, o: Outcome, stream: Bytes) -> bool {
    op matches Op::Response { there, allow_cut } && allow_cut
        && (o.answered.1 == there || o.answered.1 < there && o.answered.0 + o.answered.1 == stream.len())
}

/// `n` is the request that follows `q` where the response in `o` leads: its method, version and lines (RFC 9110 section
/// 15.4). Its target is in the contract of `as_new_call`.
pub open spec fn redirected(q: Request, o: Outcome, n: Request) -> bool {
    &&& o.response matches Some(r) && redirects(r@.status) && follows(r@.status, q.method, n.method)
        && fields::last_line(r@.fields, Name::Location) is Some
    &&& n.version == q.version
    &&& exists|auth: bool| (auth ==> trusts(q.uri, n.uri)) && n.headers.0@ == #[trigger] carried(q.headers.0@, auth)
}

/// Clause 1. The content the caller has is the final response's body as section 6.3 frames it, taken in order from the
/// stream right behind that response's head, which stands right behind the interim heads.
pub open spec fn content_is_exact(g: Grammar, s: State, o: Outcome, stream: Bytes) -> bool {
    &&& stream.take(o.used as int) == heads_bytes(s.interims) + (match s.last { Some(m) => m.bytes, None => Seq::empty() }) + s.raw
    &&& o.content@ == framing::content_of(s.framing, s.raw) && framing::within(s.framing, s.raw)
    &&& o.response is None ==> s.raw.len() == 0
    &&& o.response matches Some(r) ==> s.last is Some && s.req is Some && if s.cut {
        cut_ok(g, s.last.unwrap().bytes, r@) && s.framing is Empty
    } else {
        (g.head)(s.last.unwrap().bytes) == Some(r@) && framing::framed(s.req.unwrap().method, s.forced, r@, s.framing)
    }
}

/// Clause 2. A 1xx other than 101 is dropped, never the response, and never a reason to give up the request.
pub open spec fn interims_are_not_final(g: Grammar, s: State, o: Outcome) -> bool {
    &&& forall|i: int| 0 <= i < s.interims.len() ==>
        framing::interim((#[trigger] s.interims[i]).head.status) && (g.head)(s.interims[i].bytes) == Some(s.interims[i].head)
    &&& o.response matches Some(r) ==> !framing::interim(r@.status)
    &&& o.reuse is Some ==> o.response is Some
    &&& s.refusal matches Some(m) ==> declined(g, m)
    &&& o.response is Some ==> done_sending(s)
}

/// Clauses 3 and 4. The connection is reported reusable only when section 9.3 lets it persist, both messages are
/// complete, and it was neither upgraded, turned into a tunnel nor delimited by its close.
pub open spec fn reuse_is_right(s: State, o: Outcome) -> bool {
    o.reuse == Some(true) ==> {
        &&& o.response is Some && s.req is Some
        &&& framing::persists(s.req.unwrap(), o.response.unwrap()@)
        &&& s.sent && s.refusal is None && !s.cut && request_complete(s)
        &&& framing::complete(s.framing, s.raw) && !(s.framing is UntilClose)
        &&& o.response.unwrap()@.status != 101 && !framing::tunnel(s.req.unwrap().method, o.response.unwrap()@.status)
        &&& s.framing matches Framing::Length(n) ==> o.content@.len() == n
        &&& s.framing is Chunked ==> exists|cs: Seq<chunked::Chunk>, l: Bytes, ts: Seq<Bytes>|
            #[trigger] chunked::is_body(s.raw, cs, l, ts) && o.content@ == chunked::content(cs)
    }
}

/// Everything claimed of one exchange.
pub open spec fn result(j: Journal, o: Outcome, g: Grammar, stream: Bytes, q: Request, extra: Seq<Line>) -> bool {
    let l = j.log@@;
    let s = replay::<P>(l);
    &&& valid::<P>(l)
    &&& is_behavior::<P>(trace_of::<P>(l), g)
    &&& j.io_ok()
    &&& agrees(s, o, stream, q, extra)
    &&& content_is_exact(g, s, o, stream)
    &&& interims_are_not_final(g, s, o)
    &&& reuse_is_right(s, o)
    &&& s.out.len() + s.direct > 0 ==> request_within(s)
}

/// The theorem is stated through these views, so they are part of its statement. A change to one fails here.
pub proof fn views_fixed(q: Request, r: Response, l: Line, v: Seq<Line>, m: super::http::Method)
    ensures
        r@ == (Head { version: r.version@, status: r.status.0 as nat, fields: view_of(r.headers.0@) }),
        view_of(v).len() == v.len(),
        forall|i: int| 0 <= i < v.len() ==> #[trigger] view_of(v)[i] == (fields::Field { name: v[i].0@, value: v[i].1.0@ }),
        l.0@ == match l.0 {
            HeaderName::CONTENT_LENGTH => Name::ContentLength,
            HeaderName::TRANSFER_ENCODING => Name::TransferEncoding,
            HeaderName::CONNECTION => Name::Connection,
            HeaderName::LOCATION => Name::Location,
            _ => Name::Other,
        },
        m@ == match m {
            super::http::Method::HEAD => framing::Method::Head,
            super::http::Method::CONNECT => framing::Method::Connect,
            _ => framing::Method::Other,
        },
        (super::http::Version::HTTP_10)@ is V10, (super::http::Version::HTTP_11)@ is V11,
{
}

/// The same for what a head says, as the host's parser gives it.
pub proof fn heads_fixed<H: HeadParser>(host: &H, b: Bytes, h: RawHead, p: Parsed, n: Bytes)
    ensures
        (grammar(host).head)(b) == lift(host.head(b)), (grammar(host).partial)(b) == lift(host.partial(b)),
        lift(None) is None, lift(Some(h)) is Some == (h.version <= 1 && 100 <= h.code <= 999),
        lift(Some(h)) matches Some(r) ==> {
            &&& r.status == h.code && (r.version is V10) == (h.version == 0)
            &&& r.fields.len() == h.lines.len()
            &&& forall|i: int| 0 <= i < h.lines.len() ==>
                #[trigger] r.fields[i] == (fields::Field { name: name_of(h.lines[i].0), value: h.lines[i].1 })
        },
        p@.version == p.version.unwrap() as nat, p@.code == p.code.unwrap() as nat, p@.lines == named(raw_lines(p.headers@)),
        // the slots as they are, up to the first without a name
        raw_lines(p.headers@).len() == p.headers@.len(),
        forall|i: int| 0 <= i < p.headers@.len() ==> #[trigger] raw_lines(p.headers@)[i] == (p.headers@[i].0@, p.headers@[i].1@),
        named(Seq::empty()) == Seq::<(Bytes, Bytes)>::empty(),
        forall|l: (Bytes, Bytes), v: Seq<(Bytes, Bytes)>| #[trigger] named(seq![l] + v) == if l.0.len() == 0 { Seq::empty() } else { seq![l] + named(v) },
        reserved(n) == (!(name_of(n) is Other) || fields::same_token(n, seq![0x68u8, 0x6f, 0x73, 0x74]) || fields::same_token(n, seq![0x61u8, 0x75, 0x74, 0x68, 0x6f, 0x72, 0x69, 0x7a, 0x61, 0x74, 0x69, 0x6f, 0x6e])
            || fields::same_token(n, seq![0x63u8, 0x6f, 0x6f, 0x6b, 0x69, 0x65]) || fields::same_token(n, seq![0x65u8, 0x78, 0x70, 0x65, 0x63, 0x74])),
        name_of(n) is ContentLength == fields::same_token(n, seq![0x63u8, 0x6f, 0x6e, 0x74, 0x65, 0x6e, 0x74, 0x2d, 0x6c, 0x65, 0x6e, 0x67, 0x74, 0x68]),
        name_of(n) is TransferEncoding == fields::same_token(n, seq![0x74u8, 0x72, 0x61, 0x6e, 0x73, 0x66, 0x65, 0x72, 0x2d, 0x65, 0x6e, 0x63, 0x6f, 0x64, 0x69, 0x6e, 0x67]),
        name_of(n) is Connection == fields::same_token(n, seq![0x63u8, 0x6f, 0x6e, 0x6e, 0x65, 0x63, 0x74, 0x69, 0x6f, 0x6e]),
        name_of(n) is Location == fields::same_token(n, seq![0x6cu8, 0x6f, 0x63, 0x61, 0x74, 0x69, 0x6f, 0x6e]),
{
    assert forall|l: (Bytes, Bytes), v: Seq<(Bytes, Bytes)>| #[trigger] named(seq![l] + v) == if l.0.len() == 0 { Seq::empty() } else { seq![l] + named(v) } by {
        assert((seq![l] + v).drop_first() =~= v);
        assert((seq![l] + v)[0] == l);
    }
}

/// And for the parts of the log the host sees: each octet string taken, and each message handed out, once and in order.
pub proof fn records_fixed(l: Seq<Entry<P>>, b: Bytes, m: Msg, v: Seq<usize>, n: usize)
    ensures
        rx(seq![]).len() == 0, tx(seq![]).len() == 0,
        rx(l.push(Entry::Recv(0, Msg::In(b)))) == rx(l).push(b), tx(l.push(Entry::Send(0, m))) == tx(l).push(m),
        total(seq![]) == 0, total(v.push(n)) == total(v) + n,
{
    assert(l.push(Entry::Recv(0, Msg::In(b))).drop_last() =~= l);
    assert(l.push(Entry::Send(0, m)).drop_last() =~= l);
    assert(v.push(n).drop_last() =~= v);
}

/// The request being built: the caller's with its extra lines, and once the client has looked at them, its own behind them.
pub open spec fn builds(i: Inner, q: Request, extra: Seq<Line>) -> bool {
    if i.analyzed { exists|b: AmendedRequest, chunked: bool| b.request == q && b.headers@ == extra && #[trigger] completes(b, i.request, chunked) }
    else { i.request.request == q && i.request.headers@ == extra }
}

pub open spec fn coupled(t: Stage, o: Outcome, g: Grammar, stream: Bytes, q: Request, extra: Seq<Line>) -> bool {
    &&& t.holds() && t.inner().journal.grammar() == g
    &&& agrees(t.inner().s(), o, stream, q, extra)
    &&& t is SendRequest ==> builds(t.inner(), q, extra)
    &&& t is Redirect ==> o.response is Some && redirects(o.response.unwrap()@.status)
}

proof fn built(i: Inner, q: Request, extra: Seq<Line>)
    requires builds(i, q, extra), i.analyzed,
    ensures asks(i.request@, q, extra),
{
    let a = i.request;
    let (b, chunked) = choose|b: AmendedRequest, chunked: bool| b.request == q && b.headers@ == extra && #[trigger] completes(b, a, chunked);
    let n = extra.len() as int;
    let own = a.headers@.skip(n);
    assert(extra + own + q.headers.0@ =~= a.lines()) by {
        assert(a.headers@.take(n) == extra);
        assert(a.headers@ =~= extra + own);
    }
    assert(plain(own) == added(q, extra + q.headers.0@, chunked));
}

/// What a step took is the next part of the stream.
proof fn took(stream: Bytes, used: int, there: int, n: int)
    requires 0 <= used, 0 <= n <= there, used + there <= stream.len(),
    ensures stream.take(used) + stream.subrange(used, used + there).take(n) == stream.take(used + n),
{
    assert(stream.take(used) + stream.subrange(used, used + there).take(n) =~= stream.take(used + n));
}

/// A state of a legal log is safe, and what the clauses say of it holds of what the caller has.
proof fn conclude(j: Journal, o: Outcome, g: Grammar, stream: Bytes, q: Request, extra: Seq<Line>)
    requires j.inv(), j.grammar() == g, agrees(j.state(), o, stream, q, extra),
    ensures result(j, o, g, stream, q, extra),
{
    let l = j.log@@;
    let s = replay::<P>(l);
    legal_is_safe(l, g);
    exact_content(g, s, o, stream, q, extra);
    right_reuse(g, s, o, stream, q, extra);
}

/// A legal log is a behavior of the protocol, and leads to a safe state.
proof fn legal_is_safe(l: Seq<Entry<P>>, g: Grammar)
    requires log_inv::<P>(l, g), fully_closed::<P>(l),
    ensures is_behavior::<P>(trace_of::<P>(l), g), safe(g, replay::<P>(l)),
{
    hide(safe);
    hide(is_behavior);
    theorem_log_refines::<P>(l, g);
    let t = trace_of::<P>(l);
    theorem_safe(g, t);
    ends_at_replay(l);
    assert(safe(g, t[t.len() - 1]));
}

proof fn exact_content(g: Grammar, s: State, o: Outcome, stream: Bytes, q: Request, extra: Seq<Line>)
    requires safe(g, s), agrees(s, o, stream, q, extra),
    ensures content_is_exact(g, s, o, stream), interims_are_not_final(g, s, o),
{
}

proof fn right_reuse(g: Grammar, s: State, o: Outcome, stream: Bytes, q: Request, extra: Seq<Line>)
    requires safe(g, s), agrees(s, o, stream, q, extra),
    ensures reuse_is_right(s, o),
{
    if s.over == Some(true) { reusable_is_clean(g, s); }
}

proof fn ends_at_replay(l: Seq<Entry<P>>)
    requires fully_closed::<P>(l),
    ensures trace_of::<P>(l).len() > 0, trace_of::<P>(l).last() == replay::<P>(l),
{
    lemma_boundaries_basic::<P>(l);
    marks_change_nothing(l, boundaries::<P>(l).last());
}

proof fn marks_change_nothing(l: Seq<Entry<P>>, b: int)
    requires 0 <= b <= l.len(), forall|k: int| b <= k < l.len() ==> is_mark(#[trigger] l[k]),
    ensures replay::<P>(l.take(b)) == replay::<P>(l),
    decreases l.len() - b,
{
    if b < l.len() {
        let d = l.drop_last();
        assert(d.take(b) =~= l.take(b));
        assert(is_mark(l[l.len() - 1]));
        assert(d.push(l.last()) =~= l);
        marks_change_nothing(d, b);
        lemma_replay_push_passive::<P>(d, l.last());
    } else {
        assert(l.take(b) =~= l);
    }
}

fn room(n: usize) -> (v: Vec<u8>)
    ensures v@.len() == n,
{
    let mut v: Vec<u8> = Vec::new();
    while v.len() < n
        invariant v@.len() <= n,
        decreases n - v@.len(),
    {
        v.push(0);
    }
    v
}

fn least(a: usize, b: usize) -> (r: usize)
    ensures r <= a, r <= b, r == a || r == b,
{
    if a < b { a } else { b }
}

/// The octets that are there: `there` of them, or all that are left.
fn window<'a>(stream: &'a Vec<u8>, used: usize, there: usize) -> (r: &'a [u8])
    requires used <= stream@.len(),
    ensures
        r@.len() == there || r@.len() < there && used + r@.len() == stream@.len(),
        used + r@.len() <= stream@.len() <= usize::MAX, r@ == stream@.subrange(used as int, used + r@.len()),
        forall|n: int| 0 <= n <= r@.len() ==> stream@.take(used as int) + #[trigger] r@.take(n) == stream@.take(used + n),
{
    let end = used + least(there, stream.len() - used);
    let r = &stream.as_slice()[used..end];
    proof {
        assert forall|n: int| 0 <= n <= r@.len() implies stream@.take(used as int) + #[trigger] r@.take(n) == stream@.take(used + n) by {
            took(stream@, used as int, r@.len() as int, n);
        }
    }
    r
}

/// The head is written.
fn on_send_request(
    c: Call<SendRequest>, o: &mut Outcome, op: &Op, Ghost(g): Ghost<Grammar>, Ghost(whole): Ghost<Bytes>, Ghost(q): Ghost<Request>, Ghost(extra): Ghost<Seq<Line>>,
) -> (r: Stage)
    requires
        coupled(Stage::SendRequest(c), *old(o), g, whole, q, extra),
    ensures
        coupled(r, *o, g, whole, q, extra),
        log_grows::<P>(c.inner.journal.log@@, r.inner().journal.log@@),
        by_op(*old(o), *o, *op, whole),
        r.inner().request.request == c.inner.request.request,
{
    broadcast use super::coupling::lemma_grows_self;
    let mut c = c;
    match op {
        Op::WriteHead { room: n } => {
            let ghost before = c.inner;
            let mut buf = room(*n);
            let _ = c.write(buf.as_mut_slice());
            proof {
                if !before.analyzed && c.inner.analyzed {
                    assert(completes(before.request, c.inner.request, c.inner.state.writer.mode is Chunked));
                }
                assert(builds(c.inner, q, extra));
                if c.inner.analyzed { built(c.inner, q, extra); }
                lemma_state_match(c.inner);
            }
            Stage::SendRequest(c)
        }
        Op::Proceed => {
            if !c.can_proceed() { return Stage::SendRequest(c); }
            match c.proceed() {
                Ok(Some(SendRequestResult::Await100(c))) => { proof { lemma_state_match(c.inner); } Stage::Await100(c) }
                Ok(Some(SendRequestResult::SendBody(c))) => { proof { lemma_state_match(c.inner); } Stage::SendBody(c) }
                Ok(Some(SendRequestResult::RecvResponse(c))) => { proof { lemma_state_match(c.inner); } Stage::RecvResponse(c) }
                _ => { assert(false); vstd::pervasive::unreached() }
            }
        }
        _ => Stage::SendRequest(c),
    }
}

/// The answer to `Expect: 100-continue` is awaited.
fn on_await_100<H: HeadParser>(
    host: &H, c: Call<Await100>, o: &mut Outcome, op: &Op, stream: &Vec<u8>, Ghost(g): Ghost<Grammar>, Ghost(whole): Ghost<Bytes>, Ghost(q): Ghost<Request>, Ghost(extra): Ghost<Seq<Line>>,
) -> (r: Stage)
    requires
        coupled(Stage::Await100(c), *old(o), g, whole, q, extra),
        g == grammar(host),
        whole == stream@,
    ensures
        coupled(r, *o, g, whole, q, extra),
        log_grows::<P>(c.inner.journal.log@@, r.inner().journal.log@@),
        by_op(*old(o), *o, *op, whole),
        r.inner().request.request == c.inner.request.request,
{
    broadcast use super::coupling::lemma_grows_self;
    let mut c = c;
    match op {
        Op::Await100 { there } => {
            if !c.can_keep_await_100() { return Stage::Await100(c); }
            let input = window(stream, o.used, *there);
            o.awaited = (o.used, input.len());
            let ghost at = o.used as int;
            if let Ok(n) = c.try_read_100(host, input) {
                o.used += n;
            }
            proof {
                lemma_state_match(c.inner);
                if let Some(m) = c.inner.s().refusal {
                    let k = m.bytes.len() as int;
                    assert(m.bytes == input@.take(k));
                    assert(input@.take(k) =~= stream@.subrange(at, at + k));
                }
            }
            Stage::Await100(c)
        }
        Op::Proceed => match c.proceed() {
            Ok(Await100Result::SendBody(c)) => { proof { lemma_state_match(c.inner); } Stage::SendBody(c) }
            Ok(Await100Result::RecvResponse(c)) => { proof { lemma_state_match(c.inner); } Stage::RecvResponse(c) }
            Err(_) => { assert(false); vstd::pervasive::unreached() }
        },
        _ => Stage::Await100(c),
    }
}

/// The body is written.
fn on_send_body(
    c: Call<SendBody>, o: &mut Outcome, op: &Op, Ghost(g): Ghost<Grammar>, Ghost(whole): Ghost<Bytes>, Ghost(q): Ghost<Request>, Ghost(extra): Ghost<Seq<Line>>,
) -> (r: Stage)
    requires
        coupled(Stage::SendBody(c), *old(o), g, whole, q, extra),
    ensures
        coupled(r, *o, g, whole, q, extra),
        log_grows::<P>(c.inner.journal.log@@, r.inner().journal.log@@),
        by_op(*old(o), *o, *op, whole),
        r.inner().request.request == c.inner.request.request,
{
    broadcast use super::coupling::lemma_grows_self;
    let mut c = c;
    match op {
        Op::WriteBody { input, room: n } => {
            let mut buf = room(*n);
            if let Ok((_, k)) = c.write(input.as_slice(), buf.as_mut_slice()) {
                append(&mut o.body_out, &buf.as_slice()[..k]);
            }
            proof { lemma_state_match(c.inner); }
            Stage::SendBody(c)
        }
        Op::Direct { amount } => {
            if c.consume_direct_write(*amount).is_ok() {
                o.direct.push(*amount);
                proof { assert(o.direct@.drop_last() =~= old(o).direct@); }
            }
            proof { lemma_state_match(c.inner); }
            Stage::SendBody(c)
        }
        Op::Proceed => {
            if !c.can_proceed() { return Stage::SendBody(c); }
            let c = c.proceed().unwrap();
            proof { lemma_state_match(c.inner); }
            Stage::RecvResponse(c)
        }
        _ => Stage::SendBody(c),
    }
}

/// The response head is awaited.
fn on_recv_response<H: HeadParser>(
    host: &H, c: Call<RecvResponse>, o: &mut Outcome, op: &Op, stream: &Vec<u8>, Ghost(g): Ghost<Grammar>, Ghost(whole): Ghost<Bytes>, Ghost(q): Ghost<Request>, Ghost(extra): Ghost<Seq<Line>>,
) -> (r: Stage)
    requires
        coupled(Stage::RecvResponse(c), *old(o), g, whole, q, extra),
        g == grammar(host),
        whole == stream@,
    ensures
        coupled(r, *o, g, whole, q, extra),
        log_grows::<P>(c.inner.journal.log@@, r.inner().journal.log@@),
        by_op(*old(o), *o, *op, whole),
        r.inner().request.request == c.inner.request.request,
{
    broadcast use super::coupling::lemma_grows_self;
    let mut c = c;
    match op {
        Op::ForceBody => {
            if c.can_proceed() { return Stage::RecvResponse(c); }
            c.force_recv_body();
            o.forced = true;
            proof { lemma_state_match(c.inner); }
            Stage::RecvResponse(c)
        }
        Op::Response { there, allow_cut } => {
            if c.can_proceed() { return Stage::RecvResponse(c); }
            let at = o.used;
            let input = window(stream, at, *there);
            if let Ok((n, response)) = c.try_response(host, input, *allow_cut) {
                o.used += n;
                if response.is_some() {
                    o.response = response;
                    o.cut_allowed = *allow_cut;
                    o.answered = (at, input.len());
                }
            }
            proof { lemma_state_match(c.inner); }
            Stage::RecvResponse(c)
        }
        Op::Proceed => {
            if !c.can_proceed() { return Stage::RecvResponse(c); }
            match c.proceed().unwrap() {
                RecvResponseResult::RecvBody(c) => { proof { lemma_state_match(c.inner); } Stage::RecvBody(c) }
                RecvResponseResult::Redirect(c) => {
                    proof { lemma_state_match(c.inner); }
                    o.reuse = Some(!c.must_close_connection());
                    Stage::Redirect(c)
                }
                RecvResponseResult::Cleanup(c) => {
                    proof { lemma_state_match(c.inner); }
                    o.reuse = Some(!c.must_close_connection());
                    Stage::Cleanup(c)
                }
            }
        }
        _ => Stage::RecvResponse(c),
    }
}

/// The body is read.
fn on_recv_body(
    c: Call<RecvBody>, o: &mut Outcome, op: &Op, stream: &Vec<u8>, Ghost(g): Ghost<Grammar>, Ghost(whole): Ghost<Bytes>, Ghost(q): Ghost<Request>, Ghost(extra): Ghost<Seq<Line>>,
) -> (r: Stage)
    requires
        coupled(Stage::RecvBody(c), *old(o), g, whole, q, extra),
        whole == stream@,
    ensures
        coupled(r, *o, g, whole, q, extra),
        log_grows::<P>(c.inner.journal.log@@, r.inner().journal.log@@),
        by_op(*old(o), *o, *op, whole),
        r.inner().request.request == c.inner.request.request,
{
    broadcast use super::coupling::lemma_grows_self;
    let mut c = c;
    match op {
        Op::StopAtChunks(on) => {
            c.stop_on_chunk_boundary(*on);
            proof { lemma_state_match(c.inner); }
            Stage::RecvBody(c)
        }
        Op::Read { there, room: n } => {
            let input = window(stream, o.used, *there);
            let mut buf = room(*n);
            match c.read(input, buf.as_mut_slice()) {
                Ok((i, k)) => {
                    o.used += i;
                    append(&mut o.content, &buf.as_slice()[..k]);
                    proof {
                        lemma_state_match(c.inner);
                        assert(stream@.take(old(o).used as int) + input@.take(0) =~= stream@.take(old(o).used as int));
                        assert(old(o).content@ + buf@.take(0) =~= old(o).content@);
                    }
                    Stage::RecvBody(c)
                }
                Err(_) => Stage::Broken(c),
            }
        }
        Op::Proceed => {
            if !c.can_proceed() { return Stage::RecvBody(c); }
            match c.proceed().unwrap() {
                RecvBodyResult::Redirect(c) => {
                    proof { lemma_state_match(c.inner); }
                    o.reuse = Some(!c.must_close_connection());
                    Stage::Redirect(c)
                }
                RecvBodyResult::Cleanup(c) => {
                    proof { lemma_state_match(c.inner); }
                    o.reuse = Some(!c.must_close_connection());
                    Stage::Cleanup(c)
                }
            }
        }
        _ => Stage::RecvBody(c),
    }
}

/// The exchange is over, and the response redirects.
fn on_redirect<F: Fn(&Uri, &HeaderValue) -> Result<Uri, Error>>(
    join: &F, c: Call<Redirect>, o: &mut Outcome, op: &Op, Ghost(g): Ghost<Grammar>, Ghost(whole): Ghost<Bytes>, Ghost(q): Ghost<Request>, Ghost(extra): Ghost<Seq<Line>>,
) -> (r: (Stage, Option<Call<Prepare>>))
    requires
        coupled(Stage::Redirect(c), *old(o), g, whole, q, extra),
        forall|u: &Uri, v: &HeaderValue| call_requires(*join, (u, v)),
    ensures
        coupled(r.0, *o, g, whole, q, extra),
        log_grows::<P>(c.inner.journal.log@@, r.0.inner().journal.log@@),
        by_op(*old(o), *o, *op, whole),
        r.1 is None ==> r.0.inner().request.request == c.inner.request.request,
        r.1 matches Some(n) ==> op is Follow && redirected(c.inner.request.request, *o, n.inner.request.request),
        r.1 matches Some(c) ==> starts(c, g),
{
    broadcast use super::coupling::lemma_grows_self;
    let mut c = c;
    match op {
        Op::Follow(auth) => {
            let ghost from = c.inner.request.request;
            let r = c.as_new_call(*auth, join);
            proof {
                lemma_state_match(c.inner);
                if r matches Ok(Some(_)) {
                    let to = r->Ok_0->0.inner.request.request;
                    let a = *auth is SameHost && trusts(from.uri, to.uri);
                    assert(to.headers.0@ == carried(from.headers.0@, a));
                    assert(redirected(from, *o, to));
                }
            }
            (Stage::Redirect(c), match r { Ok(Some(next)) => Some(next), _ => None })
        }
        Op::Proceed => {
            let c = c.proceed();
            // the caller may as well ask here
            o.reuse = Some(!c.must_close_connection());
            (Stage::Cleanup(c), None)
        }
        _ => (Stage::Redirect(c), None),
    }
}

/// Only its own call sets what the caller asked for, and the response is given once.
pub open spec fn by_op(a: Outcome, z: Outcome, op: Op, stream: Bytes) -> bool {
    &&& z.forced && !a.forced ==> op is ForceBody
    &&& z.cut_allowed ==> a.cut_allowed && z.answered == a.answered || allows_cut(op, z, stream)
    &&& a.response is Some ==> z.response == a.response
}

/// One call of the caller. The second result is the call a followed redirect starts.
fn step<H: HeadParser, F: Fn(&Uri, &HeaderValue) -> Result<Uri, Error>>(
    host: &H, join: &F, t: Stage, o: &mut Outcome, op: &Op, stream: &Vec<u8>, Ghost(q): Ghost<Request>, Ghost(extra): Ghost<Seq<Line>>,
) -> (r: (Stage, Option<Call<Prepare>>))
    requires
        coupled(t, *old(o), grammar(host), stream@, q, extra),
        forall|u: &Uri, v: &HeaderValue| call_requires(*join, (u, v)),
    ensures
        coupled(r.0, *o, grammar(host), stream@, q, extra),
        log_grows::<P>(t.inner().journal.log@@, r.0.inner().journal.log@@),
        by_op(*old(o), *o, *op, stream@),
        r.1 is None ==> r.0.inner().request.request == t.inner().request.request,
        r.1 matches Some(n) ==> op is Follow && redirected(t.inner().request.request, *o, n.inner.request.request),
        r.1 matches Some(c) ==> starts(c, grammar(host)),
{
    broadcast use super::coupling::lemma_grows_self;
    let ghost g = grammar(host);
    match t {
        Stage::SendRequest(c) => (on_send_request(c, o, op, Ghost(g), Ghost(stream@), Ghost(q), Ghost(extra)), None),
        Stage::Await100(c) => (on_await_100(host, c, o, op, stream, Ghost(g), Ghost(stream@), Ghost(q), Ghost(extra)), None),
        Stage::SendBody(c) => (on_send_body(c, o, op, Ghost(g), Ghost(stream@), Ghost(q), Ghost(extra)), None),
        Stage::RecvResponse(c) => (on_recv_response(host, c, o, op, stream, Ghost(g), Ghost(stream@), Ghost(q), Ghost(extra)), None),
        Stage::RecvBody(c) => (on_recv_body(c, o, op, stream, Ghost(g), Ghost(stream@), Ghost(q), Ghost(extra)), None),
        Stage::Redirect(c) => on_redirect(join, c, o, op, Ghost(g), Ghost(stream@), Ghost(q), Ghost(extra)),
        t => (t, None),
    }
}

/// A call that has done nothing yet.
pub open spec fn starts(c: Call<Prepare>, g: Grammar) -> bool {
    &&& c.inner.prepared() && c.inner.journal.grammar() == g
    &&& c.inner.request.headers@.len() == 0
}

/// One exchange, from a new call to wherever the caller leaves it.
pub fn exchange<H: HeadParser, F: Fn(&Uri, &HeaderValue) -> Result<Uri, Error>>(host: &H, join: &F, call: Call<Prepare>, x: Exchange)
    -> (r: (Ghost<Journal>, Outcome, Option<Call<Prepare>>))
    requires
        starts(call, grammar(host)), lines_ok(x.extra@),
        forall|u: &Uri, v: &HeaderValue| call_requires(*join, (u, v)),
    ensures
        result(r.0@, r.1, grammar(host), x.stream@, call.inner.request.request, x.extra@), asked_for(r.1, x.ops@, x.stream@),
        r.2 matches Some(c) ==> redirected(call.inner.request.request, r.1, c.inner.request.request),
        r.2 matches Some(c) ==> starts(c, grammar(host)),
{
    let ghost g = grammar(host);
    let ghost q = call.inner.request.request;
    let ghost extra = x.extra@;
    let mut call = call;
    call.allow_non_standard_methods(x.allow_non_standard_methods);
    call.absolute_form(x.absolute_form);
    if x.force_send_body { call.force_send_body(); }
    let mut lines = x.extra;
    proof { assert(call.inner.request.headers@ =~= extra.take(0)); }
    let ghost mut k: int = 0;
    while lines.len() > 0
        invariant
            0 <= k <= extra.len(), lines@ == extra.skip(k), lines_ok(extra),
            call.inner.prepared(), call.inner.journal.grammar() == g,
            call.inner.request.request == q, call.inner.request.headers@ == extra.take(k),
        decreases lines@.len(),
    {
        let (name, value) = lines.remove(0);
        proof {
            assert(extra.skip(k)[0] == extra[k]);
            assert(lines@ =~= extra.skip(k + 1));
            assert(extra.take(k).push(extra[k]) =~= extra.take(k + 1));
            k = k + 1;
        }
        let _ = call.header(name, value);
    }
    proof {
        assert(extra.take(k) =~= extra);
    }
    let c = call.proceed();
    proof { lemma_state_match(c.inner); }
    let mut t = Stage::SendRequest(c);
    let mut o = Outcome { used: 0, body_out: Vec::new(), direct: Vec::new(), response: None, content: Vec::new(), reuse: None, forced: false, cut_allowed: false, awaited: (0, 0), answered: (0, 0) };
    proof {
        assert(x.stream@.take(0) =~= Seq::<u8>::empty());
        assert(o.body_out@ =~= Seq::<u8>::empty() && o.content@ =~= Seq::<u8>::empty());
    }
    let mut next: Option<Call<Prepare>> = None;
    let mut i: usize = 0;
    while i < x.ops.len()
        invariant
            i <= x.ops@.len(), g == grammar(host), coupled(t, o, g, x.stream@, q, extra), asked_for(o, x.ops@.take(i as int), x.stream@),
            next matches Some(c) ==> starts(c, g) && redirected(q, o, c.inner.request.request),
            next is None ==> t.inner().request.request == q,
            forall|u: &Uri, v: &HeaderValue| call_requires(*join, (u, v)),
        decreases x.ops@.len() - i,
    {
        let ghost before = o;
        // a redirect is followed once: `as_new_call` takes the request (host-contract.md)
        let r = if next.is_some() && matches!(x.ops[i], Op::Follow(_)) { (t, None) } else {
            step(host, join, t, &mut o, &x.ops[i], &x.stream, Ghost(q), Ghost(extra))
        };
        t = r.0;
        proof { if next is Some { assert(r.1 is None && o.response == before.response); } }
        if r.1.is_some() { next = r.1; }
        proof {
            let (a, b) = (x.ops@.take(i as int), x.ops@.take(i + 1));
            assert(b =~= a.push(x.ops@[i as int]));
            assert(b[i as int] == x.ops@[i as int]);
            assert forall|k: int| 0 <= k < a.len() implies #[trigger] a[k] == b[k] by {}
            if o.cut_allowed && before.cut_allowed && o.answered == before.answered {
                let k = choose|k: int| 0 <= k < a.len() && allows_cut(#[trigger] a[k], before, x.stream@);
                assert(allows_cut(b[k], o, x.stream@));
            }
            if o.forced && before.forced {
                let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] is ForceBody;
                assert(b[k] is ForceBody);
            }
        }
        i += 1;
    }
    let ghost j = t.inner().journal;
    proof { assert(x.ops@.take(i as int) =~= x.ops@); conclude(j, o, g, x.stream@, q, extra); }
    (Ghost(j), o, next)
}

/// The claim: a chain of exchanges, each after the first one following the last one's redirect, for any request, any
/// server and any caller. The request of a later exchange is the one the redirect built.
pub fn theorem_exec_ureq<H: HeadParser, F: Fn(&Uri, &HeaderValue) -> Result<Uri, Error>>(
    host: &H, join: &F, request: Request, xs: Vec<Exchange>,
) -> (r: Vec<(Ghost<Journal>, Outcome, Ghost<Request>)>)
    requires
        lines_ok(request.headers.0@),
        forall|i: int| 0 <= i < xs@.len() ==> lines_ok((#[trigger] xs@[i]).extra@),
        forall|u: &Uri, v: &HeaderValue| call_requires(*join, (u, v)),
    ensures
        r@.len() <= xs@.len(), xs@.len() > 0 ==> r@.len() > 0 && r@[0].2@ == request,
        forall|i: int| 0 <= i < r@.len() ==>
            result((#[trigger] r@[i]).0@, r@[i].1, grammar(host), xs@[i].stream@, r@[i].2@, xs@[i].extra@)
                && asked_for(r@[i].1, xs@[i].ops@, xs@[i].stream@),
        forall|i: int, j: int| 0 <= i && j == i + 1 && j < r@.len() ==>
            redirected((#[trigger] r@[i]).2@, r@[i].1, (#[trigger] r@[j]).2@),
{
    let ghost all = xs@;
    let ghost g = grammar(host);
    let mut xs = xs;
    let mut done: Vec<(Ghost<Journal>, Outcome, Ghost<Request>)> = Vec::new();
    let mut call = match Call::new(request, Ghost(g)) {
        Ok(c) => Some(c),
        Err(_) => { assert(false); None }
    };
    while xs.len() > 0 && call.is_some()
        invariant
            g == grammar(host), done@.len() <= all.len(), xs@ == all.skip(done@.len() as int),
            call matches Some(c) ==> starts(c, g) && (done@.len() == 0 ==> c.inner.request.request == request),
            done@.len() == 0 ==> call is Some,
            done@.len() > 0 ==> done@[0].2@ == request,
            forall|i: int| 0 <= i < all.len() ==> lines_ok((#[trigger] all[i]).extra@),
            forall|i: int| 0 <= i < done@.len() ==>
                result((#[trigger] done@[i]).0@, done@[i].1, g, all[i].stream@, done@[i].2@, all[i].extra@)
                    && asked_for(done@[i].1, all[i].ops@, all[i].stream@),
            forall|i: int, j: int| 0 <= i && j == i + 1 && j < done@.len() ==>
                redirected((#[trigger] done@[i]).2@, done@[i].1, (#[trigger] done@[j]).2@),
            done@.len() > 0 ==> (call matches Some(c) ==> redirected(done@.last().2@, done@.last().1, c.inner.request.request)),
            forall|u: &Uri, v: &HeaderValue| call_requires(*join, (u, v)),
        decreases xs@.len(),
    {
        let ghost n = done@.len() as int;
        let c = call.unwrap();
        let ghost q = c.inner.request.request;
        let x = xs.remove(0);
        proof {
            assert(x == all[n]);
            assert(xs@ =~= all.skip(n + 1));
        }
        let (j, o, next) = exchange(host, join, c, x);
        done.push((j, o, Ghost(q)));
        call = next;
    }
    done
}

} // verus!
