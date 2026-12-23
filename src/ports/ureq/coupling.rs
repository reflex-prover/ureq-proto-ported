//! The ghost journal of one call: the log of what the client did, what it took from the server and what it handed
//! out. Each action is recorded whole, at the point where its octets or its result cross the client's boundary.
use vstd::prelude::*;
use crate::protocol::Http1::*;
use crate::protocol::Http1::fields::Bytes;
use crate::protocol::Http1::framing::{content_of, Head};
use crate::protocol::ghost_log_core::*;
use crate::protocol::ghost_log_local::*;
use crate::protocol::ghost_log_handle::{GHist, GLog, apply_all};
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::ghost_log_io::{recvd_gains, recvd_same, sent_gains, sent_same, IoRec};
use super::http::Response;

verus! {

pub type Log = Seq<Entry<P>>;

/// The octets the log says were taken, one item per action.
pub open spec fn rx(l: Log) -> Seq<Bytes>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else {
        let h = rx(l.drop_last());
        match l.last() {
            Entry::Recv(_, Msg::In(b)) => h.push(b),
            _ => h,
        }
    }
}

/// The messages the log says were handed out.
pub open spec fn tx(l: Log) -> Seq<Msg>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else {
        let h = tx(l.drop_last());
        match l.last() {
            Entry::Send(_, m) => h.push(m),
            _ => h,
        }
    }
}

pub struct Journal {
    pub log: Tracked<GLog<P>>,
    pub received: Tracked<GHist<Bytes>>,
    pub sent: Tracked<GHist<Msg>>,
    pub input: Tracked<IoRec<Bytes>>,
    pub output: Tracked<IoRec<Msg>>,
}

pub open spec fn trigger_of(e: Event) -> Entry<P> {
    match takes(e) { Some(b) => Entry::Recv(0, Msg::In(b)), None => Entry::Tick }
}

/// What an action adds to the receive record.
pub open spec fn gained(e: Event) -> Seq<Bytes> {
    match takes(e) { Some(b) => seq![b], None => seq![] }
}

impl Journal {
    pub open spec fn state(&self) -> State { replay::<P>(self.log@@) }
    pub open spec fn grammar(&self) -> Grammar { self.log@.consts() }

    pub open spec fn io_ok(&self) -> bool {
        &&& self.received@@ == rx(self.log@@)
        &&& self.input@@ == self.received@@
        &&& self.sent@@ == tx(self.log@@)
        &&& self.output@@ == self.sent@@
    }

    pub open spec fn inv(&self) -> bool {
        &&& self.log@.start() == initial()
        &&& log_inv::<P>(self.log@@, self.grammar())
        &&& valid::<P>(self.log@@)
        &&& wf::<P>(self.log@@)
        &&& self.io_ok()
        &&& fully_closed::<P>(self.log@@)
        &&& self.log@.perm() is None
    }

    /// The one action `e` was recorded, with what it took and handed out.
    pub open spec fn did(&self, old: Journal, e: Event) -> bool {
        &&& self.inv() && self.grammar() == old.grammar()
        &&& self.state() == advance(old.state(), e)
        &&& recvd_gains(old.received@@, self.received@@, gained(e))
        &&& sent_gains(old.sent@@, self.sent@@, outputs(old.state(), e))
        &&& log_grows::<P>(old.log@@, self.log@@)
    }

    /// The request was given up on the head at the start of `input`, which stays there.
    pub open spec fn refused(&self, old: Journal, input: Bytes) -> bool {
        exists|k: int, h: Head| 0 <= k <= input.len() && #[trigger] self.did(old, Event::Refuse(input.take(k), h))
    }

    /// Nothing was recorded: nothing was taken from the server or handed out.
    pub open spec fn kept(&self, old: Journal) -> bool {
        &&& *self == old
        &&& recvd_same(old.received@@, self.received@@)
        &&& sent_same(old.sent@@, self.sent@@)
        &&& log_grows::<P>(old.log@@, self.log@@)
    }

    pub fn new(Ghost(g): Ghost<Grammar>) -> (j: Self)
        ensures j.inv(), j.state() == initial(), j.grammar() == g, j.received@@ == Seq::<Bytes>::empty(), j.sent@@ == Seq::<Msg>::empty(),
    {
        let tracked log = GLog::<P>::new(g);
        proof {
            GLog::<P>::lemma_spec_of(seq![], g);
            log.lemma_ok();
        }
        let tracked received = GHist::<Bytes>::new(seq![]);
        let tracked sent = GHist::<Msg>::new(seq![]);
        let tracked input = IoRec::<Bytes>::new();
        let tracked output = IoRec::<Msg>::new();
        Journal { log: Tracked(log), received: Tracked(received), sent: Tracked(sent),
            input: Tracked(input), output: Tracked(output) }
    }

    /// An action that takes nothing and hands nothing out.
    pub fn tick(&mut self, Ghost(e): Ghost<Event>)
        requires
            old(self).inv(), can(old(self).grammar(), old(self).state(), e),
            e is Request || e is Direct || e is Sent || e is Refuse || e is Force,
        ensures self.did(*old(self), e),
    {
        proof {
            record(self.log.borrow_mut(), self.received.borrow_mut(), self.sent.borrow_mut(), e);
            assert(old(self).received@@ + gained(e) =~= old(self).received@@);
            assert(old(self).sent@@ + outputs(old(self).state(), e) =~= old(self).sent@@);
        }
    }

    /// Octets of the request body go to the server.
    pub fn send_body(&mut self, bytes: &[u8])
        requires old(self).inv(), can(old(self).grammar(), old(self).state(), Event::Write(bytes@)),
        ensures self.did(*old(self), Event::Write(bytes@)),
    {
        proof {
            let e = Event::Write(bytes@);
            record(self.log.borrow_mut(), self.received.borrow_mut(), self.sent.borrow_mut(), e);
            self.output.borrow_mut().cross(seq![Msg::Out(bytes@)]);
            assert(old(self).received@@ + gained(e) =~= old(self).received@@);
        }
    }

    /// An interim response is taken from the server and dropped.
    pub fn drop_interim(&mut self, bytes: &[u8], Ghost(h): Ghost<Head>)
        requires old(self).inv(), can(old(self).grammar(), old(self).state(), Event::Interim(bytes@, h)),
        ensures self.did(*old(self), Event::Interim(bytes@, h)),
    {
        proof {
            let e = Event::Interim(bytes@, h);
            record(self.log.borrow_mut(), self.received.borrow_mut(), self.sent.borrow_mut(), e);
            self.input.borrow_mut().cross(seq![bytes@]);
            assert(old(self).sent@@ + outputs(old(self).state(), e) =~= old(self).sent@@);
        }
    }

    /// The final response head is taken from the server and given to the caller.
    pub fn give_response(&mut self, bytes: &[u8], response: &Response, Ghost(e): Ghost<Event>)
        requires
            old(self).inv(), can(old(self).grammar(), old(self).state(), e),
            e == Event::Cut(bytes@, response@) || e is Final && e->Final_0 == bytes@ && e->Final_1 == response@,
        ensures self.did(*old(self), e),
    {
        proof {
            record(self.log.borrow_mut(), self.received.borrow_mut(), self.sent.borrow_mut(), e);
            self.input.borrow_mut().cross(seq![bytes@]);
            self.output.borrow_mut().cross(seq![Msg::Response(response@)]);
        }
    }

    /// Octets of the response body are taken from the server, and the content in them given to the caller.
    pub fn give_body(&mut self, bytes: &[u8], data: &[u8])
        requires
            old(self).inv(), can(old(self).grammar(), old(self).state(), Event::Body(bytes@)),
            old(self).state().body == content_of(old(self).state().framing, old(self).state().raw),
            content_of(old(self).state().framing, old(self).state().raw + bytes@) == old(self).state().body + data@,
        ensures
            self.did(*old(self), Event::Body(bytes@)),
            self.sent@@ == old(self).sent@@.push(Msg::Data(data@)),
            self.state().body == old(self).state().body + data@,
    {
        proof {
            let s = self.state();
            let e = Event::Body(bytes@);
            assert((s.body + data@).skip(s.body.len() as int) =~= data@);
            record(self.log.borrow_mut(), self.received.borrow_mut(), self.sent.borrow_mut(), e);
            self.input.borrow_mut().cross(seq![bytes@]);
            self.output.borrow_mut().cross(seq![Msg::Data(data@)]);
            assert(old(self).sent@@ + seq![Msg::Data(data@)] =~= old(self).sent@@.push(Msg::Data(data@)));
        }
    }

    /// The exchange is over, and the caller is told whether the connection can be used again.
    pub fn report(&mut self, reuse: bool)
        requires old(self).inv(), can(old(self).grammar(), old(self).state(), Event::Over(reuse)),
        ensures self.did(*old(self), Event::Over(reuse)),
    {
        proof {
            let e = Event::Over(reuse);
            record(self.log.borrow_mut(), self.received.borrow_mut(), self.sent.borrow_mut(), e);
            self.output.borrow_mut().cross(seq![Msg::Reusable(reuse)]);
            assert(old(self).received@@ + gained(e) =~= old(self).received@@);
        }
    }
}

/// A log grows from itself; every step that records nothing relies on it.
pub broadcast proof fn lemma_grows_self(l: Log)
    ensures #[trigger] log_grows::<P>(l, l),
{
    assert(l.take(l.len() as int) =~= l);
}

proof fn projections(l: Log, x: Entry<P>)
    ensures
        rx(l.push(x)) == match x {
            Entry::Recv(_, Msg::In(b)) => rx(l).push(b),
            _ => rx(l),
        },
        tx(l.push(x)) == match x {
            Entry::Send(_, m) => tx(l).push(m),
            _ => tx(l),
        },
{
    assert(l.push(x).drop_last() =~= l);
}

/// One action, whole: its permission first, then its write, its message if it has one, and the close.
proof fn record(tracked g: &mut GLog<P>, tracked received: &mut GHist<Bytes>, tracked sent: &mut GHist<Msg>, e: Event)
    requires
        old(g).start() == initial(), old(g).perm() is None, fully_closed::<P>(old(g)@), valid::<P>(old(g)@),
        old(received)@ == rx(old(g)@), old(sent)@ == tx(old(g)@),
        can(old(g).consts(), replay::<P>(old(g)@), e),
    ensures
        g.start() == initial(), g.consts() == old(g).consts(), g.perm() is None, fully_closed::<P>(g@), valid::<P>(g@),
        log_inv::<P>(g@, g.consts()), wf::<P>(g@),
        replay::<P>(g@) == advance(replay::<P>(old(g)@), e),
        received@ == rx(g@), sent@ == tx(g@),
        received@ == old(received)@ + gained(e),
        sent@ == old(sent)@ + outputs(replay::<P>(old(g)@), e),
        log_grows::<P>(old(g)@, g@),
{
    g.lemma_ok();
    let l = g@;
    let s = replay::<P>(l);
    let t = advance(s, e);
    let x = trigger_of(e);
    let out = outputs(s, e);
    let perm = Perm::<P> { label: e, post: t, sends: out };
    let w = seq![((), t)];
    assert(apply_all::<P>(s, w) == t) by {
        reveal_with_fuel(apply_all, 2);
        assert(w.drop_first() =~= seq![]);
    }
    lemma_seg_open::<P>(l, x, g.consts());
    lemma_log_grows_push::<P>(l, x);
    lemma_valid_push::<P>(l, x);
    projections(l, x);
    g.open_with(x, perm, w);
    if let Some(b) = takes(e) { received.push(b); }
    assert(received@ =~= old(received)@ + gained(e));

    let l1 = g@;
    let set = Entry::<P>::Set((), t);
    lemma_seg_set::<P>(l1, (), t, g.consts());
    lemma_log_grows_push::<P>(l1, set);
    lemma_log_grows_trans::<P>(l, l1, l1.push(set));
    lemma_valid_push::<P>(l1, set);
    projections(l1, set);
    g.set_next((), t);
    assert(w.drop_first() =~= seq![]);

    if out.len() > 0 {
        let l2 = g@;
        let m = out[0];
        let dst = if m is Out { 0int } else { 1int };
        let msg = Entry::<P>::Send(dst, m);
        lemma_seg_send::<P>(l2, dst, m, g.consts());
        lemma_log_grows_push::<P>(l2, msg);
        lemma_log_grows_trans::<P>(l, l2, l2.push(msg));
        lemma_valid_push::<P>(l2, msg);
        projections(l2, msg);
        assert(perm.sends.take(0) =~= seq![]);
        g.send(dst, m);
        sent.push(m);
    }
    assert(sent@ =~= old(sent)@ + out);

    let l3 = g@;
    let close = Entry::<P>::Close(e);
    assert(seg_sends::<P>(l3) =~= perm.sends);
    lemma_log_grows_push::<P>(l3, close);
    lemma_log_grows_trans::<P>(l, l3, l3.push(close));
    lemma_valid_push::<P>(l3, close);
    projections(l3, close);
    lemma_replay_push_passive::<P>(l3, close);
    g.lemma_owed();
    g.close_done();
    g.lemma_ok();
}

} // verus!
