//! HTTP/1.1 client protocol
//!
//! Sans-IO protocol impl, which means "writing" and "reading" are made via buffers
//! rather than the Write/Read std traits.
use core::marker::PhantomData;
use vstd::prelude::*;
use crate::protocol::Http1::{self, initial, reusable, State};
use crate::protocol::Http1::fields::{last_line, Name};
use crate::protocol::Http1::framing::{content_of, persists, redirection, request_declares, tunnel, Framing};

use crate::ports::ureq::body::{BodyReader, BodyWriter, SenderMode};
use crate::ports::ureq::close_reason::{CloseReason, Reasons};
use crate::ports::ureq::coupling::Journal;
use crate::ports::ureq::http::{HeaderValue, Method, StatusCode};

pub mod amended;
pub mod prepare;
pub mod sendreq;
pub mod await100;
pub mod sendbody;
pub mod recvresp;
pub mod recvbody;
pub mod redirect;

use amended::{fresh, lines_ok, AmendedRequest};

verus! {

/// Max number of headers to parse from an HTTP response
pub const MAX_RESPONSE_HEADERS: usize = 128;

/// State types for the Call state machine.
// [port, T5] the macro `call_state!` expanded; the names it kept for `Debug` are dropped
pub mod state {
    pub struct Prepare(());
    pub struct SendRequest(());
    pub struct Await100(());
    pub struct SendBody(());
    pub struct RecvResponse(());
    pub struct RecvBody(());
    pub struct Redirect(());
    pub struct Cleanup(());
}
use state::*;

/// A state machine for an HTTP request/response cycle.
// [port, T1] visible to the specification
pub struct Call<S> {
    pub inner: Inner,
    pub _ph: PhantomData<S>,
}

/// Internal state of a Call.
pub struct Inner {
    pub request: AmendedRequest,
    pub analyzed: bool,
    pub state: BodyState,
    pub close_reason: Reasons,
    pub force_recv_body: bool,
    pub force_send_body: bool,
    pub await_100_continue: bool,
    pub status: Option<StatusCode>,
    pub location: Option<HeaderValue>,
    pub journal: Journal,
}

/// State of the request/response body.
pub struct BodyState {
    pub phase: RequestPhase,
    pub writer: BodyWriter,
    pub reader: Option<BodyReader>,
    pub allow_non_standard_methods: bool,
    pub absolute_form: bool,
    pub stop_on_chunk_boundary: bool,
}

/// Phases of sending an HTTP request.
#[derive(Clone, Copy)]
pub enum RequestPhase {
    Line,
    Headers(usize),
    Body,
}

// ---- how the log represents a call, state by state ----

/// The states of the machine; a redirect and a cleanup both follow the end of the exchange.
pub enum At {
    Prepare,
    SendRequest,
    Await100,
    SendBody,
    RecvResponse,
    RecvBody,
    Over,
}

impl Inner {
    /// The state the log leads to.
    pub open spec fn s(self) -> State { self.journal.state() }

    /// The same state, field by field, with its source. Octets that have crossed are not kept by the code, so most of
    /// it is the log's; `state_match` says how the code stands to each such field.
    pub open spec fn state(self) -> State {
        State {
            req: self.s().req, // [replay]
            out: self.s().out, // [replay]
            direct: self.s().direct, // [replay]
            sent: self.s().sent, // [replay]
            refusal: self.s().refusal, // [replay]
            forced: self.force_recv_body, // [code]
            taken: self.s().taken, // [replay]
            interims: self.s().interims, // [replay]
            last: self.s().last, // [replay]
            framing: self.s().framing, // [replay]
            cut: self.s().cut, // [replay]
            raw: self.s().raw, // [replay]
            body: self.s().body, // [replay]
            over: self.s().over, // [replay]
        }
    }

    /// What holds of a call in each state of the machine.
    /// - `req`: when: from the end of the head to the end of the exchange; relation: the call's request, its amendments
    ///   included; before that, none.
    /// - `out`: when: the body is being sent; relation: with `direct`, what the writer has left of the declared body, or
    ///   for chunked a run of whole chunks, ended exactly if the writer has ended (`BodyWriter::stands`).
    /// - `direct`: when: as `out`; relation: as `out`, and zero for chunked.
    /// - `sent`: when: before the response is awaited; relation: false; after it, true unless `refusal` is present.
    /// - `refusal`: when: always; relation: present only with a reason to close.
    /// - `taken`: when: always; relation: none in the code, which reports the octets used and forgets them.
    /// - `interims`: when: always; relation: as `taken`.
    /// - `last`: when: a reader is set; relation: present, with the status the call holds; otherwise absent.
    /// - `framing`: when: a reader is set; relation: the reader's mode (`BodyReader::stands`).
    /// - `cut`: when: a reader is set; relation: true only with an empty framing and a reason to close.
    /// - `raw`: when: a reader is set; relation: the reader stands after exactly these octets (`BodyReader::stands`).
    /// - `body`: when: always; relation: the content in `raw`.
    /// - `over`: when: the exchange has ended; relation: the opposite of having a reason to close; otherwise absent.
    pub open spec fn state_match(self, at: At) -> bool {
        &&& self.s() == self.state()
        &&& match at {
            At::Prepare => self.prepared(),
            At::SendRequest => self.sending(),
            At::Await100 => self.awaiting(),
            At::SendBody => self.sending_body(),
            At::RecvResponse => self.receiving(),
            At::RecvBody => self.reading(),
            At::Over => self.over(),
        }
    }

    /// The caller is told to close the connection.
    pub open spec fn closes(self) -> bool { self.close_reason@.len() > 0 }

    pub open spec fn base(self) -> bool {
        &&& self.journal.inv()
        &&& lines_ok(self.request.lines())
        &&& !self.closes() ==> !self.request.asks_close() && self.request.request.version is HTTP_11
    }

    /// The body mode before the request's headers were looked at.
    pub open spec fn wanted(self) -> bool {
        fresh(self.state.writer, if self.state.writer.mode is None { Framing::Empty } else { Framing::Chunked })
    }

    /// The writer stands where the octets sent leave the body the request declares.
    pub open spec fn writes(self) -> bool {
        exists|f: Framing| #[trigger] request_declares(self.request@, f) && self.state.writer.stands(f, self.s().out, self.s().direct)
    }

    /// The request is out, and no final response has come.
    pub open spec fn asked(self) -> bool {
        let s = self.s();
        &&& s.req == Some(self.request@)
        &&& s.last is None && s.over is None && !s.cut
        &&& s.raw.len() == 0 && s.body.len() == 0
        &&& s.forced == self.force_recv_body
        &&& self.state.reader is None
    }

    pub open spec fn prepared(self) -> bool {
        &&& self.base() && self.s() == initial()
        &&& self.state.phase is Line && self.state.reader is None && !self.analyzed && !self.force_recv_body
        &&& self.close_reason@.len() <= 1 || self.close_reason@.len() == 2 && self.close_reason@.contains(CloseReason::ClientConnectionClose)
        &&& self.wanted()
    }

    pub open spec fn sending(self) -> bool {
        &&& self.base()
        &&& self.state.reader is None && !self.force_recv_body
        &&& self.close_reason@.len() <= 2
        &&& if self.analyzed {
            &&& self.request.request.method == Method::CONNECT ==> self.request.request.uri.authority is Some
            &&& self.writes()
        } else {
            self.wanted()
        }
        &&& match self.state.phase {
            RequestPhase::Line => self.s() == initial(),
            RequestPhase::Headers(i) => self.s() == initial() && i <= self.request.lines().len(),
            RequestPhase::Body => {
                self.analyzed && self.asked() && !self.s().sent && self.s().refusal is None && self.s().out.len() == 0 && self.s().direct == 0
            },
        }
    }

    pub open spec fn awaiting(self) -> bool {
        let s = self.s();
        &&& self.base() && self.asked() && !s.sent && s.out.len() == 0 && s.direct == 0
        &&& if s.refusal is Some {
            self.closes() && self.close_reason@.len() <= 3 && !self.await_100_continue && self.state.writer.mode is None
        } else {
            self.close_reason@.len() <= 2 && self.writes() && self.state.writer.body_left()
        }
    }

    pub open spec fn sending_body(self) -> bool {
        &&& self.base() && self.asked() && !self.s().sent && self.s().refusal is None
        &&& self.close_reason@.len() <= 2 && self.writes() && !(self.state.writer.mode is None)
    }

    /// The redirect target is the response's last Location line.
    pub open spec fn leads_on(self) -> bool {
        (match self.location { Some(v) => Some(v@), None => None }) == last_line(self.s().last.unwrap().head.fields, Name::Location)
    }

    /// The reader stands where the octets taken leave the final response's body.
    pub open spec fn reads(self) -> bool {
        let s = self.s();
        &&& s.req == Some(self.request@) && s.forced == self.force_recv_body
        &&& s.last is Some && s.over is None && (s.cut ==> s.framing is Empty)
        &&& self.state.reader is Some && self.state.reader.unwrap().stands(s.framing, s.raw)
        &&& s.body == content_of(s.framing, s.raw)
        &&& self.status is Some && self.status.unwrap()@ == s.last.unwrap().head.status
        &&& self.leads_on()
        // no reason to close was found, so there is none
        &&& !self.closes() ==> s.sent && s.refusal is None && !s.cut && persists(self.request@, s.last.unwrap().head)
    }

    pub open spec fn receiving(self) -> bool {
        let s = self.s();
        &&& self.base() && (s.sent || s.refusal is Some) && (s.refusal is Some ==> self.closes())
        &&& if self.state.reader is None {
            self.asked() && self.close_reason@.len() <= 3
        } else {
            self.reads() && s.raw.len() == 0 && self.close_reason@.len() <= 5
        }
    }

    pub open spec fn reading(self) -> bool {
        &&& self.base() && self.reads()
        &&& self.s().framing is UntilClose ==> self.closes()
    }

    /// The exchange is over, and the verdict the log reports is the one the caller is given.
    pub open spec fn over(self) -> bool {
        &&& self.journal.inv() && lines_ok(self.request.lines())
        &&& self.s().over == Some(!self.closes()) && self.s().forced == self.force_recv_body
        &&& self.s().last is Some && self.leads_on() && self.status is Some && self.status.unwrap()@ == self.s().last.unwrap().head.status
    }

    fn is_redirect(&self) -> (r: bool)
        ensures r == (self.status matches Some(v) && redirects(v@)),
    {
        match self.status {
            // 304 is a redirect code, but it has no location header and
            // thus we don't consider it a redirection.
            Some(v) => v.is_redirection() && v != StatusCode::NOT_MODIFIED,
            None => false,
        }
    }
}

impl BodyState {
    fn need_response_body(&self) -> (r: bool)
        ensures r == !(self.reader matches Some(b) && (b is NoBody || b == BodyReader::LengthDelimited(0))),
    {
        !matches!(
            self.reader,
            Some(BodyReader::NoBody) | Some(BodyReader::LengthDelimited(0))
        )
    }
}

impl RequestPhase {
    fn is_prelude(&self) -> (r: bool)
        ensures r == !(self is Body),
    {
        matches!(self, RequestPhase::Line | RequestPhase::Headers(_))
    }

    fn is_body(&self) -> (r: bool)
        ensures r == (self is Body),
    {
        matches!(self, RequestPhase::Body)
    }
}

impl<S> Call<S> {
    // [port, T10]
    fn wrap(inner: Inner) -> (r: Call<S>)
        ensures r.inner == inner,
    {
        Call {
            inner,
            _ph: PhantomData,
        }
    }
}

/// A 3xx other than 304 is followed.
pub open spec fn redirects(status: nat) -> bool { redirection(status) && status != 304 }

/// Possible state transitions after sending a request.
pub enum SendRequestResult {
    /// Expect-100/Continue mechanic.
    Await100(Call<Await100>),

    /// Send the request body.
    SendBody(Call<SendBody>),

    /// Receive the response.
    RecvResponse(Call<RecvResponse>),
}

/// Possible state transitions after awaiting a 100 Continue response.
pub enum Await100Result {
    /// Send the request body.
    SendBody(Call<SendBody>),

    /// Receive server response.
    RecvResponse(Call<RecvResponse>),
}

/// Possible state transitions after receiving a response.
pub enum RecvResponseResult {
    /// Receive a response body.
    RecvBody(Call<RecvBody>),

    /// Follow a redirect.
    Redirect(Call<Redirect>),

    /// Run cleanup.
    Cleanup(Call<Cleanup>),
}

/// Possible state transitions after receiving a response body.
pub enum RecvBodyResult {
    /// Follow a redirect.
    Redirect(Call<Redirect>),

    /// Go to cleanup.
    Cleanup(Call<Cleanup>),
}

/// Strategy for preserving authorization headers during redirects.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Structural)]
pub enum RedirectAuthHeaders {
    /// Never preserve the `authorization` header in redirects.
    Never,
    /// Preserve the `authorization` header when the redirect is to the same host
    /// and the scheme is the same or HTTPS.
    SameHost,
}

impl Call<Cleanup> {
    /// Tell if we must close the connection.
    pub fn must_close_connection(&self) -> (r: bool)
        requires self.inner.over(),
        ensures self.inner.s().over == Some(!r),
    {
        self.close_reason().is_some()
    }

    /// If we are closing the connection, give a reason.
    // [port, T8]
    pub fn close_reason(&self) -> (r: Option<CloseReason>)
        ensures r is Some == self.inner.closes(),
    {
        self.inner.close_reason.first()
    }
}

/// Each state's own invariant is the whole match: the fields the code holds are the log's.
pub proof fn lemma_state_match(i: Inner)
    ensures
        i.prepared() ==> i.state_match(At::Prepare),
        i.sending() ==> i.state_match(At::SendRequest),
        i.awaiting() ==> i.state_match(At::Await100),
        i.sending_body() ==> i.state_match(At::SendBody),
        i.receiving() ==> i.state_match(At::RecvResponse),
        i.reading() ==> i.state_match(At::RecvBody),
        i.over() ==> i.state_match(At::Over),
{
}

/// The end of the exchange: the connection is reported reusable exactly when no reason to close it was found.
pub proof fn can_end(i: Inner)
    requires
        i.reads(),
        Http1::framing::complete(i.s().framing, i.s().raw) || i.s().framing is UntilClose && i.closes(),
    ensures Http1::can(i.journal.grammar(), i.s(), Http1::Event::Over(!i.closes())),
{
}

} // verus!
