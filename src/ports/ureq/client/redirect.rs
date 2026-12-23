use vstd::prelude::*;
use crate::protocol::Http1::Event;

use crate::protocol::Http1::fields::{self, Fields, Name};
use crate::ports::ureq::close_reason::CloseReason;
use crate::ports::ureq::error::Error;
use crate::ports::ureq::http::{header, without, HeaderValue, Method, StatusCode, Uri};

use super::amended::{line_ok, lines_ok};
use super::prepare::{asks_continue, needs_body};
use super::state::{Cleanup, Prepare, Redirect};
use super::{Call, RedirectAuthHeaders};

verus! {

broadcast use crate::ports::ureq::coupling::lemma_grows_self;

impl Call<Redirect> {
    /// Construct a new `Call` by following the redirect.
    // [port, T6] `join` is `previous.new_uri_from_location`: `http::Uri`'s parser and the RFC 3986 join are the host's
    // [port, T3] [port, T7] [port, T8]
    pub fn as_new_call<F: Fn(&Uri, &HeaderValue) -> Result<Uri, Error>>(
        &mut self,
        redirect_auth_headers: RedirectAuthHeaders,
        join: &F,
    ) -> (r: Result<Option<Call<Prepare>>, Error>)
        requires old(self).inner.over(), forall|u: &Uri, v: &HeaderValue| call_requires(*join, (u, v)),
        ensures
            self.inner.over(), self.inner.journal.kept(old(self).inner.journal), self.inner.close_reason == old(self).inner.close_reason,
            !(r matches Ok(Some(_))) ==> self.inner == old(self).inner,
            r matches Ok(Some(c)) ==> c.inner.prepared()
                && c.inner.await_100_continue == asks_continue(c.inner.request.request.headers.0@)
                && (if needs_body(c.inner.request.request.method) { c.inner.state.writer.mode is Chunked } else { c.inner.state.writer.mode is None })
                && c.inner.request.headers@.len() == 0 && c.inner.journal.grammar() == self.inner.journal.grammar()
                && c.inner.journal.received@@.len() == 0 && c.inner.journal.sent@@.len() == 0
                && no_body(c.inner.request.request.headers@) && lines_ok(c.inner.request.request.headers.0@)
                // the new target is what the host makes of the old one and the response's last Location line
                && (exists|v: &HeaderValue| fields::last_line(self.inner.s().last.unwrap().head.fields, Name::Location) == Some(v@)
                    && #[trigger] call_ensures(*join, (&old(self).inner.request.request.uri, v), Ok(c.inner.request.request.uri)))
                && c.inner.request.request.version == old(self).inner.request.request.version
                && follows(self.inner.s().last.unwrap().head.status, old(self).inner.request.request.method, c.inner.request.request.method)
                && c.inner.request.request.headers.0@ == carried(old(self).inner.request.request.headers.0@,
                    redirect_auth_headers is SameHost && trusts(old(self).inner.request.request.uri, c.inner.request.request.uri)),
    {
        let header = match &self.inner.location {
            Some(v) => v,
            None => return Err(Error::NoLocationHeader),
        };

        if header.is_empty() {
            return Ok(None);
        }
        if !header.is_str() {
            return Err(Error::BadLocationHeader);
        }

        // Unwrap is OK, because we can't be here without having read a response.
        let status = self.inner.status.unwrap();
        let method = *self.inner.request.method();

        // A new uri by combining the base from the previous request and the new location.
        let uri = join(self.inner.request.uri(), header)?;

        // Perform the redirect method differently depending on 3xx code.
        let new_method = if status.is_redirect_retaining_status() {
            if method.need_request_body() {
                // only resend the request if it cannot have a body
                return Ok(None);
            } else if method == Method::DELETE {
                // NOTE: DELETE is intentionally excluded: https://stackoverflow.com/questions/299628
                return Ok(None);
            } else {
                method
            }
        } else {
            // this is to follow how curl does it. POST, PUT etc change
            // to GET on a redirect.
            if method == Method::GET || method == Method::HEAD {
                method
            } else if method == Method::QUERY
                && (status == StatusCode::MOVED_PERMANENTLY || status == StatusCode::FOUND)
            {
                // QUERY does not change to GET on 301/302: https://www.rfc-editor.org/rfc/rfc10008#section-2.5
                return Ok(None);
            } else {
                Method::GET
            }
        };

        // Previous request
        let ghost before = self.inner.request;
        let mut request = self.inner.request.take_request();
        proof {
            assert forall|i: int| 0 <= i < request.headers.0@.len() implies line_ok(#[trigger] request.headers.0@[i]) by {
                assert(before.lines()[before.headers@.len() + i] == request.headers.0@[i]);
            }
            assert forall|i: int| 0 <= i < self.inner.request.lines().len() implies line_ok(#[trigger] self.inner.request.lines()[i]) by {
                assert(before.lines()[i] == self.inner.request.lines()[i]);
            }
        }

        // The calculated redirect method
        request.method = new_method;

        let keep_auth_header = match redirect_auth_headers {
            RedirectAuthHeaders::Never => false,
            RedirectAuthHeaders::SameHost => can_redirect_auth_header(&request.uri, &uri),
        };

        // The redirect URI
        request.uri = uri;

        // Mutate the original request to remove headers we cannot keep in the redirect.
        let ghost l0 = request.headers.0@;
        if !keep_auth_header {
            request.headers.remove(&header::AUTHORIZATION);
        }
        let ghost l1 = request.headers.0@;
        proof { kept(l0, l1); }
        request.headers.remove(&header::COOKIE);
        let ghost l2 = request.headers.0@;
        proof { kept(l1, l2); }
        request.headers.remove(&header::CONTENT_LENGTH);
        let ghost l3 = request.headers.0@;
        proof { kept(l2, l3); }
        // [fix F9: undisclosed]
        request.headers.remove(&header::TRANSFER_ENCODING);
        proof {
            kept(l3, request.headers.0@);
            no_body_fields(l3, request.headers.0@);
        }

        // Next state
        let next = Call::new(request, Ghost(self.inner.journal.grammar()))?;

        Ok(Some(next))
    }

    /// The redirect status.
    pub fn status(&self) -> (r: StatusCode)
        requires self.inner.over(),
        ensures r@ == self.inner.s().last.unwrap().head.status,
    {
        self.inner.status.unwrap()
    }

    /// Whether we must close the connection corresponding to the current call.
    pub fn must_close_connection(&self) -> (r: bool)
        requires self.inner.over(),
        ensures self.inner.s().over == Some(!r),
    {
        self.close_reason().is_some()
    }

    /// If we are closing the connection, give a reason why.
    // [port, T8]
    pub fn close_reason(&self) -> (r: Option<CloseReason>)
        ensures r is Some == self.inner.closes(),
    {
        self.inner.close_reason.first()
    }

    /// Proceed to the cleanup state.
    pub fn proceed(self) -> (r: Call<Cleanup>)
        requires self.inner.over(),
        ensures r.inner == self.inner,
    {
        Call::wrap(self.inner)
    }
}

/// The method the new request has: the same for 307 and 308, and for the others GET, or HEAD again. QUERY
/// stays QUERY after a 301 or 302 (RFC 10008 section 2.5), which the client leaves to the caller.
pub open spec fn follows(status: nat, before: Method, after: Method) -> bool {
    after == if status == 307 || status == 308 || before is HEAD || before is QUERY && (status == 301 || status == 302) { before } else { Method::GET }
}

/// Credentials may go from one target to the other: the same host, and the same scheme or HTTPS.
pub open spec fn trusts(prev: Uri, next: Uri) -> bool {
    &&& match (prev.host, next.host) { (Some(a), Some(b)) => a@ == b@, (None, None) => true, _ => false }
    &&& prev.https == next.https || next.https == Some(true)
}

/// The caller's lines a new request keeps, in order.
pub open spec fn carried(v: Seq<crate::ports::ureq::http::Line>, auth: bool) -> Seq<crate::ports::ureq::http::Line> {
    let v = if auth { v } else { without(v, header::AUTHORIZATION) };
    without(without(without(v, header::COOKIE), header::CONTENT_LENGTH), header::TRANSFER_ENCODING)
}

/// No field declares a body: the new request has none of the old one's (RFC 9110 section 15.4).
pub open spec fn no_body(f: Fields) -> bool { !fields::has(f, Name::ContentLength) && !fields::has(f, Name::TransferEncoding) }

proof fn no_body_fields(a: Seq<crate::ports::ureq::http::Line>, b: Seq<crate::ports::ureq::http::Line>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i]).0.same(header::CONTENT_LENGTH),
        forall|i: int| 0 <= i < b.len() ==> !(#[trigger] b[i]).0.same(header::TRANSFER_ENCODING),
        forall|i: int| 0 <= i < b.len() ==> a.contains(#[trigger] b[i]),
    ensures no_body(crate::ports::ureq::http::fields(b)),
{
    let f = crate::ports::ureq::http::fields(b);
    assert forall|i: int| 0 <= i < f.len() implies !((#[trigger] f[i]).name is ContentLength) && !(f[i].name is TransferEncoding) by {
        assert(f[i] == crate::ports::ureq::http::field(b[i]));
        let j = choose|j: int| 0 <= j < a.len() && a[j] == b[i];
        assert(!a[j].0.same(header::CONTENT_LENGTH));
    }
}

/// Lines taken from good lines are good.
proof fn kept(a: Seq<crate::ports::ureq::http::Line>, b: Seq<crate::ports::ureq::http::Line>)
    requires lines_ok(a), b == a || forall|i: int| 0 <= i < b.len() ==> a.contains(#[trigger] b[i]),
    ensures lines_ok(b),
{
    if b != a {
        assert forall|i: int| 0 <= i < b.len() implies line_ok(#[trigger] b[i]) by {
            let j = choose|j: int| 0 <= j < a.len() && a[j] == b[i];
            assert(line_ok(a[j]));
        }
    }
}

// [port, T7]
fn can_redirect_auth_header(prev: &Uri, next: &Uri) -> (r: bool)
    ensures r == trusts(*prev, *next),
{
    let same_host = match (&prev.host, &next.host) {
        (Some(a), Some(b)) => same_bytes(a, b),
        (None, None) => true,
        _ => false,
    };
    let same_scheme = match (prev.https, next.https) {
        (Some(a), Some(b)) => a == b,
        (None, None) => true,
        _ => false,
    };
    let secure = match next.https { Some(b) => b, None => false };
    same_host && (same_scheme || secure)
}

// [port, T9]
fn same_bytes(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures r == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let mut i: usize = 0;
    while i < a.len()
        invariant i <= a@.len(), a@.len() == b@.len(), forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    proof { assert(a@ =~= b@); }
    true
}

} // verus!
