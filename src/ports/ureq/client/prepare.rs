use vstd::prelude::*;
use crate::protocol::Http1::{initial, Grammar};
use crate::protocol::Http1::fields::{line_lists, Bytes};

use crate::ports::ureq::body::BodyWriter;
use crate::ports::ureq::close_reason::{CloseReason, Reasons};
use crate::ports::ureq::coupling::Journal;
use crate::ports::ureq::error::Error;
use crate::ports::ureq::ext;
use crate::ports::ureq::http::{header, HeaderMap, HeaderName, HeaderValue, Line, Method, Request, Uri, Version};

use super::amended::{line_ok, lines_ok, AmendedRequest};
use super::state::{Prepare, SendRequest};
use super::{BodyState, Call, Inner, RequestPhase};

verus! {

broadcast use crate::ports::ureq::coupling::lemma_grows_self;

// [port, T4] `b"close"`: Verus does not relate a byte string to its octets
pub(crate) fn close_bytes() -> (r: [u8; 5])
    ensures r@ == crate::protocol::Http1::fields::close_token(),
{
    let r = [b'c', b'l', b'o', b's', b'e'];
    proof { assert(r@ =~= crate::protocol::Http1::fields::close_token()); }
    r
}

// [port, T4]
pub(crate) fn keep_alive_bytes() -> (r: [u8; 10])
    ensures r@ == crate::protocol::Http1::fields::keep_alive_token(),
{
    let r = [b'k', b'e', b'e', b'p', b'-', b'a', b'l', b'i', b'v', b'e'];
    proof { assert(r@ =~= crate::protocol::Http1::fields::keep_alive_token()); }
    r
}

// [port, T4]
fn continue_bytes() -> (r: [u8; 12])
    ensures r@ == continue_token(),
{
    let r = [b'1', b'0', b'0', b'-', b'c', b'o', b'n', b't', b'i', b'n', b'u', b'e'];
    proof { assert(r@ =~= continue_token()); }
    r
}

/// `100-continue`
pub open spec fn continue_token() -> Bytes { seq![0x31u8, 0x30, 0x30, 0x2d, 0x63, 0x6f, 0x6e, 0x74, 0x69, 0x6e, 0x75, 0x65] }

/// Some Expect line lists `100-continue` (RFC 9110 section 10.1.1).
pub open spec fn asks_continue(v: Seq<Line>) -> bool {
    exists|i: int| 0 <= i < v.len() && (#[trigger] v[i]).0 is EXPECT && line_lists(v[i].1@, continue_token())
}

/// The methods whose requests have a body unless their fields say otherwise.
pub open spec fn needs_body(m: Method) -> bool { m == Method::POST || m == Method::PUT || m == Method::PATCH || m == Method::QUERY }

impl Call<Prepare> {
    /// Create a new Call instance from an HTTP request.
    // [port, T4] [port, T6] [port, T7] [port, T11]
    pub fn new(request: Request, Ghost(g): Ghost<Grammar>) -> (r: Result<Self, Error>)
        requires lines_ok(request.headers.0@),
        ensures r matches Ok(c) && c.inner.prepared() && c.inner.journal.grammar() == g
            && c.inner.request.request == request && c.inner.request.headers@.len() == 0
            && c.inner.journal.received@@.len() == 0 && c.inner.journal.sent@@.len() == 0
            && c.inner.await_100_continue == asks_continue(request.headers.0@)
            && (if needs_body(request.method) { c.inner.state.writer.mode is Chunked } else { c.inner.state.writer.mode is None }),
    {
        let mut close_reason = Reasons::new();

        if request.version == Version::HTTP_10 {
            // request.analyze() in CallHolder::new() ensures the only versions are HTTP 1.0 and 1.1
            close_reason.push(CloseReason::CloseDelimitedBody)
        }

        if ext::has(&request.headers.0, header::CONNECTION, &close_bytes()) {
            proof { assert(close_reason@.push(CloseReason::ClientConnectionClose).last() == CloseReason::ClientConnectionClose); }
            close_reason.push(CloseReason::ClientConnectionClose);
        }

        let need_request_body = request.method.need_request_body();
        let await_100_continue = ext::has(&request.headers.0, header::EXPECT, &continue_bytes());

        let request = AmendedRequest::new(request);

        let default_body_mode = if need_request_body {
            BodyWriter::new_chunked()
        } else {
            BodyWriter::new_none()
        };

        let inner = Inner {
            request,
            analyzed: false,
            state: BodyState {
                phase: RequestPhase::Line,
                writer: default_body_mode,
                reader: None,
                allow_non_standard_methods: false,
                absolute_form: false,
                stop_on_chunk_boundary: false,
            },
            close_reason,
            force_send_body: false,
            force_recv_body: false,
            await_100_continue,
            status: None,
            location: None,
            journal: Journal::new(Ghost(g)),
        };

        Ok(Call::wrap(inner))
    }

    pub fn method(&self) -> (r: &Method)
        ensures *r == self.inner.request.request.method,
    {
        self.inner.request.method()
    }

    pub fn uri(&self) -> (r: &Uri)
        ensures *r == self.inner.request.request.uri,
    {
        self.inner.request.uri()
    }

    pub fn version(&self) -> (r: Version)
        ensures r == self.inner.request.request.version,
    {
        self.inner.request.version()
    }

    // [port, T7]
    pub fn headers(&self) -> (r: &HeaderMap)
        ensures *r == self.inner.request.request.headers,
    {
        &self.inner.request.request.headers
    }

    /// Set whether to allow non-standard HTTP methods.
    pub fn allow_non_standard_methods(&mut self, v: bool)
        requires old(self).inner.prepared(),
        ensures self.inner.prepared(), self.inner.journal.kept(old(self).inner.journal), self.inner == (Inner { state: BodyState { allow_non_standard_methods: v, ..old(self).inner.state }, ..old(self).inner }),
    {
        self.inner.state.allow_non_standard_methods = v;
    }

    pub fn absolute_form(&mut self, v: bool)
        requires old(self).inner.prepared(),
        ensures self.inner.prepared(), self.inner.journal.kept(old(self).inner.journal), self.inner == (Inner { state: BodyState { absolute_form: v, ..old(self).inner.state }, ..old(self).inner }),
    {
        self.inner.state.absolute_form = v;
    }

    /// Add more headers to the call
    // [port, T4] [port, T7]
    pub fn header(&mut self, key: HeaderName, value: HeaderValue) -> (r: Result<(), Error>)
        requires old(self).inner.prepared(), line_ok((key, value)),
        ensures
            r is Ok, self.inner.prepared(), self.inner.journal.kept(old(self).inner.journal),
            self.inner.request.request == old(self).inner.request.request,
            self.inner.request.headers@ == old(self).inner.request.headers@.push((key, value)),
            self.inner == (Inner { request: self.inner.request, close_reason: self.inner.close_reason, ..old(self).inner }),
    {
        self.inner.request.set_header(key, value);
        // https://www.rfc-editor.org/rfc/rfc9112#section-9.6
        let has_close = self.inner.request.has(header::CONNECTION, &close_bytes());
        let reason = CloseReason::ClientConnectionClose;
        let already_marked = self.inner.close_reason.contains(&reason);
        if has_close && !already_marked {
            proof { assert(self.inner.close_reason@.push(reason).last() == reason); }
            self.inner.close_reason.push(reason);
        }
        Ok(())
    }

    /// Convert the state to send body despite method.
    pub fn force_send_body(&mut self)
        requires old(self).inner.prepared(),
        ensures self.inner.prepared(), self.inner.journal.kept(old(self).inner.journal), self.inner == (Inner { force_send_body: true, ..old(self).inner }),
    {
        self.inner.force_send_body = true;
    }

    /// Continue to the next call state.
    pub fn proceed(self) -> (r: Call<SendRequest>)
        requires self.inner.prepared(),
        ensures r.inner.sending(), r.inner == self.inner,
    {
        Call::wrap(self.inner)
    }
}

} // verus!
