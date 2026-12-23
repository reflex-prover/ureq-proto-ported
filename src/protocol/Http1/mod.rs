//! One HTTP/1.1 exchange as the client's end of a connection sees it (RFC 9112, RFC 9110). The state holds what
//! has crossed the connection and what the caller was given; each action is one thing the client does.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol};
use crate::protocol::ghost_log_local::LocalInv;

pub mod fields;
pub mod chunked;
pub mod framing;
pub mod safety;

use fields::*;
use framing::*;

verus! {

/// How a head is read from its octets: which octet strings are a complete response head, and what a head that
/// has not arrived in full says so far. The grammar of a head is not part of this model; it is the constant the
/// model is run with, and every theorem holds for any choice of it.
pub struct Grammar {
    pub head: spec_fn(Bytes) -> Option<Head>,
    pub partial: spec_fn(Bytes) -> Option<Head>,
}

/// A response head received in full.
pub struct Received {
    pub bytes: Bytes,
    pub head: Head,
}

pub struct State {
    /// The request, once its head is out.
    pub req: Option<Req>,
    /// The octets of the request body sent so far, and how many more the caller sent past this client.
    pub out: Bytes,
    pub direct: nat,
    /// The whole request is out.
    pub sent: bool,
    /// The client has given up sending the request body, on seeing this head, which it left where it was.
    pub refusal: Option<Received>,
    /// The caller asked for a body the response's status or the method rules out.
    pub forced: bool,
    /// Every octet taken from the server.
    pub taken: Bytes,
    pub interims: Seq<Received>,
    /// The final response, and the framing of its body.
    pub last: Option<Received>,
    pub framing: Framing,
    /// The final response's head was cut short, and the caller accepts that for a redirect.
    pub cut: bool,
    /// The octets after the final head, and the content given to the caller.
    pub raw: Bytes,
    pub body: Bytes,
    /// The exchange is over; whether the connection was reported reusable.
    pub over: Option<bool>,
}

pub open spec fn initial() -> State {
    State {
        req: None, out: Seq::empty(), direct: 0, sent: false, refusal: None, forced: false,
        taken: Seq::empty(), interims: Seq::empty(), last: None, framing: Framing::Empty, cut: false,
        raw: Seq::empty(), body: Seq::empty(), over: None,
    }
}

pub enum Event {
    /// The request head is out.
    Request(Req),
    /// Part of the request body goes to the server.
    Write(Bytes),
    /// The caller sent this many octets of the body itself.
    Direct(nat),
    /// The request is complete.
    Sent,
    /// The client will not send the rest of the request: these octets, not taken yet, answer it.
    Refuse(Bytes, Head),
    Force,
    /// A 1xx other than 101 is taken and dropped.
    Interim(Bytes, Head),
    /// The final response head is taken and given to the caller.
    Final(Bytes, Head, Framing),
    /// A redirect whose head never ends is given to the caller, who asked for it.
    Cut(Bytes, Head),
    /// Octets of the body are taken, and the content in them given to the caller.
    Body(Bytes),
    /// The exchange is over, and the connection is reported reusable or not.
    Over(bool),
}

pub enum Msg {
    /// Octets taken from the server.
    In(Bytes),
    /// Octets for the server.
    Out(Bytes),
    /// The response, content and verdict given to the caller.
    Response(Head),
    Data(Bytes),
    Reusable(bool),
}

/// The request body sent so far is all of it.
pub open spec fn request_complete(s: State) -> bool {
    s.req matches Some(r) && exists|f: Framing| #[trigger] request_declares(r, f) && match f {
        Framing::Length(n) => s.out.len() + s.direct == n,
        _ => s.direct == 0 && complete(f, s.out),
    }
}

/// The request body sent so far is no more than its own framing allows.
pub open spec fn request_within(s: State) -> bool {
    s.req matches Some(r) && exists|f: Framing| #[trigger] request_declares(r, f) && match f {
        Framing::Length(n) => s.out.len() + s.direct <= n,
        _ => s.direct == 0 && within(f, s.out),
    }
}

/// The client has nothing more to send.
pub open spec fn done_sending(s: State) -> bool { s.sent || s.refusal is Some }

/// A truncated redirect: what arrived names a 3xx with a Location to follow, and no complete head is in it. The
/// caller sees its lines, with "Connection: close" in place of the server's options.
pub open spec fn cut_ok(g: Grammar, b: Bytes, h: Head) -> bool {
    (g.partial)(b) matches Some(p) && {
        &&& forall|n: int| 0 <= n <= b.len() ==> (g.head)(#[trigger] b.take(n)) is None
        &&& redirection(p.status)
        &&& last_line(p.fields, Name::Location) matches Some(l) && l.len() > 0
        &&& h.version == p.version && h.status == p.status
        &&& lists(h.fields, Name::Connection, close_token())
        &&& other_lines(h.fields, Name::Connection) == other_lines(p.fields, Name::Connection)
    }
}

/// The server answered before it had the whole request: a head, or as much of one as has its status, that is no interim
/// response. A 1xx says nothing about the request (RFC 9110 section 15.2), so it is no reason to give up.
pub open spec fn declined(g: Grammar, m: Received) -> bool {
    &&& !interim(m.head.status)
    &&& (g.head)(m.bytes) == Some(m.head) || (g.partial)(m.bytes) == Some(m.head)
}

/// The exchange leaves the connection ready for another request: section 9.3, and nothing of either message
/// left unsent or unread.
pub open spec fn reusable(s: State) -> bool {
    &&& s.sent && s.refusal is None && !s.cut
    &&& complete(s.framing, s.raw)
    &&& s.req matches Some(r) && s.last matches Some(m) && persists(r, m.head)
}

pub open spec fn can(g: Grammar, s: State, e: Event) -> bool {
    &&& s.over is None
    &&& match e {
        Event::Request(r) => s.req is None,
        Event::Write(_) | Event::Direct(_) => {
            &&& s.req is Some && !s.sent && s.refusal is None && s.last is None
            &&& request_within(advance(s, e))
        },
        Event::Sent => !s.sent && s.refusal is None && request_complete(s),
        Event::Refuse(b, h) => s.req is Some && !s.sent && s.refusal is None && declined(g, Received { bytes: b, head: h }),
        Event::Force => s.last is None,
        Event::Interim(b, h) => s.req is Some && s.last is None && (g.head)(b) == Some(h) && interim(h.status),
        Event::Final(b, h, f) => {
            &&& s.req matches Some(r) && framed(r.method, s.forced, h, f)
            &&& s.last is None && (g.head)(b) == Some(h) && !interim(h.status) && done_sending(s)
        },
        Event::Cut(b, h) => s.req is Some && s.last is None && cut_ok(g, b, h) && done_sending(s),
        Event::Body(b) => s.last is Some && !s.cut && within(s.framing, s.raw + b),
        // A message is not over before its end, and only an exchange that leaves the connection clean lets it
        // be used again. Reporting it unusable is always allowed.
        Event::Over(reuse) => {
            &&& s.last is Some
            &&& complete(s.framing, s.raw) || s.framing is UntilClose
            &&& reuse ==> reusable(s)
        },
    }
}

pub open spec fn advance(s: State, e: Event) -> State {
    match e {
        Event::Request(r) => State { req: Some(r), ..s },
        Event::Write(b) => State { out: s.out + b, ..s },
        Event::Direct(n) => State { direct: s.direct + n, ..s },
        Event::Sent => State { sent: true, ..s },
        Event::Refuse(b, h) => State { refusal: Some(Received { bytes: b, head: h }), ..s },
        Event::Force => State { forced: true, ..s },
        Event::Interim(b, h) => State {
            taken: s.taken + b, interims: s.interims.push(Received { bytes: b, head: h }), ..s
        },
        Event::Final(b, h, f) => State {
            taken: s.taken + b, last: Some(Received { bytes: b, head: h }), framing: f, ..s
        },
        Event::Cut(b, h) => State {
            taken: s.taken + b, last: Some(Received { bytes: b, head: h }), framing: Framing::Empty, cut: true, ..s
        },
        Event::Body(b) => State { taken: s.taken + b, raw: s.raw + b, body: content_of(s.framing, s.raw + b), ..s },
        Event::Over(reuse) => State { over: Some(reuse), ..s },
    }
}

/// What the action hands out.
pub open spec fn outputs(s: State, e: Event) -> Seq<Msg> {
    match e {
        Event::Write(b) => seq![Msg::Out(b)],
        Event::Final(_, h, _) | Event::Cut(_, h) => seq![Msg::Response(h)],
        Event::Body(b) => seq![Msg::Data(content_of(s.framing, s.raw + b).skip(s.body.len() as int))],
        Event::Over(reuse) => seq![Msg::Reusable(reuse)],
        _ => seq![],
    }
}

/// The octets an action takes from the server.
pub open spec fn takes(e: Event) -> Option<Bytes> {
    match e {
        Event::Interim(b, _) | Event::Final(b, _, _) | Event::Cut(b, _) | Event::Body(b) => Some(b),
        _ => None,
    }
}

pub struct P;

impl LogProtocol for P {
    type State = State;
    type Label = Event;
    type Field = ();
    type Value = State;
    type Msg = Msg;
    type Mark = ();
    type Consts = Grammar;

    open spec fn mark_expose(_m: ()) -> bool { false }
    open spec fn init() -> State { initial() }
    open spec fn init_ok(s: State, _c: Grammar) -> bool { s == initial() }
    open spec fn apply(_s: State, _f: (), v: State) -> State { v }
    open spec fn enabled(_s: State, e: Entry<P>) -> bool {
        match e {
            Entry::Recv(i, m) => i == 0 && m is In,
            Entry::Send(i, m) => i == if m is Out { 0int } else { 1int } && !(m is In),
            Entry::Tick | Entry::Set(_, _) | Entry::Close(_) => true,
            _ => false,
        }
    }
    open spec fn action_holds(e: Event, s: State, t: State, c: Grammar, sent: Seq<Msg>) -> bool {
        can(c, s, e) && t == advance(s, e) && sent == outputs(s, e)
    }
    open spec fn next(s: State, t: State, c: Grammar) -> bool {
        exists|e: Event| can(c, s, e) && t == #[trigger] advance(s, e)
    }
    proof fn lemma_init_ok(_c: Grammar) {}
    proof fn lemma_action_next(e: Event, s: State, t: State, _c: Grammar, sent: Seq<Msg>) {}
}

impl LocalInv for P {
    open spec fn label_compatible(e: Event, trigger: Option<Entry<P>>) -> bool {
        match takes(e) {
            Some(b) => trigger == Some(Entry::<P>::Recv(0, Msg::In(b))),
            None => trigger == Some(Entry::<P>::Tick),
        }
    }
    open spec fn dst_ok(e: Event, _trigger: Option<Entry<P>>, dst: int) -> bool {
        dst == if e is Write { 0int } else { 1int }
    }
}

} // verus!
