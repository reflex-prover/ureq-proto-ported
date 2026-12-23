use vstd::prelude::*;
use crate::protocol::Http1::fields::{self, all_digits, chunked_token, close_token, is_ows, last_of, length_is, line_is, line_lists, lists, number, split, trim, trim_end, trim_start, Bytes, Fields, Name};
use crate::protocol::Http1::framing::{self, request_declares, Framing, Req};

use crate::ports::ureq::body::{chunked_bytes, parse_content_length_value, BodyWriter, SenderMode};
use crate::ports::ureq::error::Error;
use crate::ports::ureq::ext;
use crate::ports::ureq::http::{well_named, field, fields as view_of, header, HeaderMap, HeaderName, HeaderValue, Line, Method, Request, Uri, Version};
use crate::ports::ureq::util::Writer;

verus! {

/// `Request` with amends.
///
/// We don't want to have a mutable `Request`, and we also want to avoid cloning the headers.
// [port, T1] visible to the specification
pub struct AmendedRequest {
    pub request: Request,
    pub headers: Vec<Line>,
}

/// The local caller's part (host-contract.md): a Transfer-Encoding line it writes itself ends in `chunked`, and a name is
/// held as the `http` crate holds it.
pub open spec fn line_ok(l: Line) -> bool {
    &&& well_named(l.0)
    &&& l.0@ is TransferEncoding ==> (last_of(split(l.1@)) matches Some(e) && fields::same_token(e, chunked_token()))
}

pub open spec fn lines_ok(v: Seq<Line>) -> bool { forall|i: int| 0 <= i < v.len() ==> line_ok(#[trigger] v[i]) }

/// Some line has this name.
pub open spec fn has_line(v: Seq<Line>, key: HeaderName) -> bool { exists|i: int| 0 <= i < v.len() && (#[trigger] v[i]).0.same(key) }

/// `n` in decimal digits.
pub open spec fn digits(n: nat) -> Bytes
    decreases n,
{
    (if n >= 10 { digits(n / 10) } else { Seq::empty() }).push((0x30 + n % 10) as u8)
}

/// The host of the target, with the port unless it is the scheme's own (RFC 9110 section 7.2).
pub open spec fn host_text(u: Uri) -> Bytes {
    match u.port {
        Some(p) => if p == (if u.https == Some(true) { 443u16 } else { 80u16 }) { u.host.unwrap()@ } else { u.host.unwrap()@.push(0x3a) + digits(p as nat) },
        None => u.host.unwrap()@,
    }
}

/// RFC 4648 section 4: the letter for six bits.
pub open spec fn letter(v: int) -> u8 {
    if v < 26 { (0x41 + v) as u8 } else if v < 52 { (0x61 + v - 26) as u8 } else if v < 62 { (0x30 + v - 52) as u8 } else if v == 62 { 0x2b } else { 0x2f }
}

/// RFC 4648 section 4.
pub open spec fn base64(v: Bytes) -> Bytes
    decreases v.len(),
{
    if v.len() == 0 { Seq::empty() } else {
        let a = v[0] as int;
        let b = if v.len() > 1 { v[1] as int } else { 0 };
        let c = if v.len() > 2 { v[2] as int } else { 0 };
        seq![
            letter(a / 4), letter((a % 4) * 16 + b / 16),
            if v.len() > 1 { letter((b % 16) * 4 + c / 64) } else { 0x3d },
            if v.len() > 2 { letter(c % 64) } else { 0x3d },
        ] + (if v.len() <= 3 { Seq::empty() } else { base64(v.skip(3)) })
    }
}

/// `Basic`, and the target's user and password (RFC 7617 section 2).
pub open spec fn basic_text(u: Uri) -> Bytes {
    seq![0x42u8, 0x61, 0x73, 0x69, 0x63, 0x20] + base64(u.userinfo.unwrap().0@.push(0x3a) + u.userinfo.unwrap().1@)
}

/// Lines as octets.
pub open spec fn plain(v: Seq<Line>) -> Seq<(HeaderName, Bytes)> { v.map_values(|l: Line| (l.0, l.1@)) }

pub open spec fn added_host(q: Request, v: Seq<Line>) -> Seq<(HeaderName, Bytes)> {
    if has_line(v, header::HOST) { Seq::empty() }
    else if q.method is CONNECT { if q.uri.authority is Some { seq![(HeaderName::HOST, q.uri.authority.unwrap()@)] } else { Seq::empty() } }
    else if q.uri.host is Some { seq![(HeaderName::HOST, host_text(q.uri))] } else { Seq::empty() }
}

pub open spec fn added_credentials(q: Request, v: Seq<Line>) -> Seq<(HeaderName, Bytes)> {
    if q.uri.authority is Some && !(q.method is CONNECT) && q.uri.userinfo is Some && !has_line(v, header::AUTHORIZATION) {
        seq![(HeaderName::AUTHORIZATION, basic_text(q.uri))]
    } else { Seq::empty() }
}

pub open spec fn added_coding(v: Seq<Line>, chunked: bool) -> Seq<(HeaderName, Bytes)> {
    if chunked && declares_nothing(view_of(v)) { seq![(HeaderName::TRANSFER_ENCODING, chunked_token())] } else { Seq::empty() }
}

/// Exactly the lines the client adds to `q`, whose lines are `v`: a Host and the target's credentials unless the caller
/// gave its own, and the coding of a body no line declares.
pub open spec fn added(q: Request, v: Seq<Line>, chunked: bool) -> Seq<(HeaderName, Bytes)> {
    added_host(q, v) + added_credentials(q, v) + added_coding(v, chunked)
}

/// `b` is `a` with the lines the client adds, behind the caller's extra ones.
pub open spec fn completes(a: AmendedRequest, b: AmendedRequest, chunked: bool) -> bool {
    &&& b.request == a.request
    &&& a.headers@.len() <= b.headers@.len() && b.headers@.take(a.headers@.len() as int) == a.headers@
    &&& plain(b.headers@.skip(a.headers@.len() as int)) == added(a.request, a.lines(), chunked)
}

/// Each step added its part.
pub proof fn completed(a: AmendedRequest, b1: AmendedRequest, b2: AmendedRequest, b: AmendedRequest, chunked: bool)
    requires
        b1.request == a.request, b2.request == a.request, b.request == a.request,
        appended(a, b1, added_host(a.request, a.lines())), appended(b1, b2, added_credentials(a.request, a.lines())),
        appended(b2, b, added_coding(a.lines(), chunked)),
    ensures completes(a, b, chunked),
{
    let n = a.headers@.len() as int;
    assert(b.headers@.take(n) =~= a.headers@) by {
        assert forall|i: int| 0 <= i < n implies b.headers@[i] == a.headers@[i] by {
            assert(b.headers@[i] == b.headers@.take(b2.headers@.len() as int)[i]);
            assert(b2.headers@[i] == b2.headers@.take(b1.headers@.len() as int)[i]);
            assert(b1.headers@[i] == b1.headers@.take(n)[i]);
        }
    }
    let (x, y, z) = (b1.headers@.skip(n), b2.headers@.skip(b1.headers@.len() as int), b.headers@.skip(b2.headers@.len() as int));
    assert(b.headers@.skip(n) =~= x + y + z) by {
        assert(b1.headers@ == b2.headers@.take(b1.headers@.len() as int) && b2.headers@ == b.headers@.take(b2.headers@.len() as int));
    }
    assert(plain(x + y + z) =~= plain(x) + plain(y) + plain(z));
}

pub open spec fn appended(a: AmendedRequest, b: AmendedRequest, l: Seq<(HeaderName, Bytes)>) -> bool {
    &&& a.headers@.len() <= b.headers@.len() && b.headers@.take(a.headers@.len() as int) == a.headers@
    &&& plain(b.headers@.skip(a.headers@.len() as int)) == l
}

pub proof fn appended_none(a: AmendedRequest)
    ensures appended(a, a, Seq::empty()),
{
    assert(a.headers@.take(a.headers@.len() as int) =~= a.headers@);
    assert(plain(a.headers@.skip(a.headers@.len() as int)) =~= Seq::empty());
}

pub proof fn appended_one(a: AmendedRequest, b: AmendedRequest, l: Line)
    requires b.headers@ == a.headers@.push(l),
    ensures appended(a, b, seq![(l.0, l.1@)]),
{
    assert(b.headers@.take(a.headers@.len() as int) =~= a.headers@);
    assert(plain(b.headers@.skip(a.headers@.len() as int)) =~= seq![(l.0, l.1@)]);
}

impl AmendedRequest {
    /// Every header line in the order written: the amendments, then the request's own.
    pub open spec fn lines(self) -> Seq<Line> { self.headers@ + self.request.headers.0@ }

    pub open spec fn view(self) -> Req {
        Req { method: self.request.method@, version: self.request.version@, fields: view_of(self.lines()) }
    }

    pub open spec fn asks_close(self) -> bool { lists(self@.fields, Name::Connection, close_token()) }

    // [port, T7]
    pub fn new(request: Request) -> (r: Self)
        ensures r.request == request, r.headers@.len() == 0, r.lines() == request.headers.0@,
    {
        let r = AmendedRequest {
            request,
            headers: Vec::new(),
        };
        proof { assert(r.lines() =~= request.headers.0@); }
        r
    }

    // [port, T7]
    pub fn take_request(&mut self) -> (r: Request)
        ensures r == old(self).request, self.headers == old(self).headers, self.request.headers.0@.len() == 0,
    {
        // [port, T9] `mem::replace` as `mem::swap`
        let mut empty = Request::empty();
        core::mem::swap(&mut self.request, &mut empty);
        empty
    }

    // [port, T7]
    pub fn uri(&self) -> (r: &Uri)
        ensures *r == self.request.uri,
    {
        &self.request.uri
    }

    // [port, T7]
    pub fn method(&self) -> (r: &Method)
        ensures *r == self.request.method,
    {
        &self.request.method
    }

    // [port, T7]
    pub fn version(&self) -> (r: Version)
        ensures r == self.request.version,
    {
        self.request.version
    }

    // [port, T10] the conversions to `HeaderName` and `HeaderValue` happen before the call
    // [port, T7]
    pub fn set_header(&mut self, name: HeaderName, value: HeaderValue)
        ensures
            self.request == old(self).request,
            self.headers@ == old(self).headers@.push((name, value)),
            lines_ok(old(self).lines()) && line_ok((name, value)) ==> lines_ok(self.lines()),
            !(name@ is Connection) ==> self.asks_close() == old(self).asks_close(),
            old(self).asks_close() ==> self.asks_close(),
    {
        self.headers.push((name, value));
        proof {
            let n = old(self).headers@.len() as int;
            let (a, b) = (old(self).lines(), self.lines());
            assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i]) == if i < n { a[i] } else if i == n { (name, value) } else { a[i - 1] } by {}
            assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i]) == if i < n { b[i] } else { b[i + 1] } by {}
            let (f, g) = (view_of(a), view_of(b));
            if old(self).asks_close() {
                let i = choose|i: int| 0 <= i < f.len() && (#[trigger] f[i]).name is Connection && line_lists(f[i].value, close_token());
                let j = if i < n { i } else { i + 1 };
                assert(g[j] == f[i]);
            }
            if !(name@ is Connection) && self.asks_close() {
                let j = choose|j: int| 0 <= j < g.len() && (#[trigger] g[j]).name is Connection && line_lists(g[j].value, close_token());
                assert(j != n);
                let i = if j < n { j } else { j - 1 };
                assert(f[i] == g[j]);
            }
        }
    }

    /// `self.headers().has(key, token)`
    // [port, T7]
    pub fn has(&self, key: HeaderName, token: &[u8]) -> (r: bool)
        requires !(key is Other),
        ensures !(key@ is Other) ==> r == lists(self@.fields, key@, token@),
    {
        // [port, T3] the chained iterator as its two parts
        let (k1, k2) = (copy_key(&key), copy_key(&key));
        let a = ext::has(&self.headers, k1, token);
        let b = ext::has(&self.request.headers.0, k2, token);
        proof {
            let (x, y) = (view_of(self.headers@), view_of(self.request.headers.0@));
            assert(self@.fields =~= x + y);
            if !(key@ is Other) { lists_parts(x, y, key@, token@); }
        }
        a || b
    }

    /// `self.headers_get_all(key).count() > 1`
    fn several(&self, key: &HeaderName) -> (r: bool)
        requires !(key is Other),
        ensures !r ==> forall|i: int, j: int| 0 <= i < j < self.lines().len() ==> !((#[trigger] self.lines()[i]).0.same(*key) && (#[trigger] self.lines()[j]).0.same(*key)),
    {
        // [port, T3] the chained iterator and `count` as two loops that stop at the second line
        let mut seen = false;
        let mut i: usize = 0;
        while i < self.headers.len()
            invariant
                i <= self.headers@.len(),
                forall|a: int, b: int| 0 <= a < b < i ==> !((#[trigger] self.lines()[a]).0.same(*key) && (#[trigger] self.lines()[b]).0.same(*key)),
                !seen ==> forall|a: int| 0 <= a < i ==> !(#[trigger] self.lines()[a]).0.same(*key),
            decreases self.headers@.len() - i,
        {
            proof { assert(self.lines()[i as int] == self.headers@[i as int]); }
            if self.headers[i].0.is(key) {
                if seen { return true; }
                seen = true;
            }
            i += 1;
        }
        let ghost n = self.headers@.len() as int;
        let mut i: usize = 0;
        while i < self.request.headers.0.len()
            invariant
                i <= self.request.headers.0@.len(), n == self.headers@.len(),
                forall|a: int, b: int| 0 <= a < b < n + i ==> !((#[trigger] self.lines()[a]).0.same(*key) && (#[trigger] self.lines()[b]).0.same(*key)),
                !seen ==> forall|a: int| 0 <= a < n + i ==> !(#[trigger] self.lines()[a]).0.same(*key),
            decreases self.request.headers.0@.len() - i,
        {
            proof { assert(self.lines()[n + i] == self.request.headers.0@[i as int]); }
            if self.request.headers.0[i].0.is(key) {
                if seen { return true; }
                seen = true;
            }
            i += 1;
        }
        false
    }

    /// `self.headers_get(key)`
    // [port, T3]
    fn headers_get(&self, key: &HeaderName) -> (r: Option<&HeaderValue>)
        requires !(key is Other),
        ensures
            r matches Some(v) ==> exists|i: int| 0 <= i < self.lines().len() && (#[trigger] self.lines()[i]).0.same(*key) && self.lines()[i].1 == *v,
            r is None ==> forall|i: int| 0 <= i < self.lines().len() ==> !(#[trigger] self.lines()[i]).0.same(*key),
    {
        let mut i: usize = 0;
        while i < self.headers.len()
            invariant i <= self.headers@.len(), forall|a: int| 0 <= a < i ==> !(#[trigger] self.lines()[a]).0.same(*key),
            decreases self.headers@.len() - i,
        {
            proof { assert(self.lines()[i as int] == self.headers@[i as int]); }
            if self.headers[i].0.is(key) { return Some(&self.headers[i].1); }
            i += 1;
        }
        let ghost n = self.headers@.len() as int;
        let mut i: usize = 0;
        while i < self.request.headers.0.len()
            invariant
                i <= self.request.headers.0@.len(), n == self.headers@.len(),
                forall|a: int| 0 <= a < n + i ==> !(#[trigger] self.lines()[a]).0.same(*key),
            decreases self.request.headers.0@.len() - i,
        {
            proof { assert(self.lines()[n + i] == self.request.headers.0@[i as int]); }
            if self.request.headers.0[i].0.is(key) { return Some(&self.request.headers.0[i].1); }
            i += 1;
        }
        None
    }

    // [port, T9] `count()`; the sum of two lengths in memory does not saturate
    // [port, T3]
    pub fn headers_len(&self) -> (r: usize)
        ensures r <= self.lines().len(),
    {
        self.headers.len().saturating_add(self.request.headers.0.len())
    }

    /// `self.all_headers().nth(index)`
    // [port, T3]
    pub fn line(&self, index: usize) -> (r: &Line)
        requires index < self.lines().len(),
        ensures *r == self.lines()[index as int],
    {
        if index < self.headers.len() { &self.headers[index] } else { &self.request.headers.0[index - self.headers.len()] }
    }

    // [port, T3] [port, T4] [port, T7]
    pub fn analyze(&self, wanted_mode: BodyWriter, allow_non_standard_methods: bool) -> (r: Result<RequestInfo, Error>)
        requires
            lines_ok(self.lines()),
            fresh(wanted_mode, if wanted_mode.mode is None { Framing::Empty } else { Framing::Chunked }),
        ensures
            r matches Ok(i) ==> self.settles(i) && (!i.req_body_header ==> i.body_mode == wanted_mode)
                && i.req_body_header == !declares_nothing(self@.fields)
                && i.req_host_header == has_line(self.lines(), header::HOST) && i.req_auth_header == has_line(self.lines(), header::AUTHORIZATION),
    {
        let v = self.request.version;
        let m = self.method();

        if !allow_non_standard_methods {
            m.verify_version(v)?;
        }

        if self.several(&header::HOST) {
            return Err(Error::TooManyHostHeaders);
        }

        if self.several(&header::CONTENT_LENGTH) {
            return Err(Error::TooManyContentLengthHeaders);
        }

        let mut req_host_header = false;
        if let Some(h) = self.headers_get(&header::HOST) {
            if !h.is_str() {
                return Err(Error::BadHostHeader);
            }
            req_host_header = true;
        }

        let mut req_auth_header = false;
        if let Some(h) = self.headers_get(&header::AUTHORIZATION) {
            if !h.is_str() {
                return Err(Error::BadAuthorizationHeader);
            }
            req_auth_header = true;
        }

        // We control what we send: a single header line holding a single
        // number. A comma separated list must not reach the wire.
        let content_length = match self.headers_get(&header::CONTENT_LENGTH) {
            Some(h) => {
                let n = parse_content_length_value(h.as_bytes())?;
                proof {
                    number_line(h@, n as nat);
                    let f = self@.fields;
                    let k = choose|i: int| 0 <= i < self.lines().len() && (#[trigger] self.lines()[i]).0.same(header::CONTENT_LENGTH) && self.lines()[i].1 == *h;
                    assert(f[k] == field(self.lines()[k]));
                    assert(fields::has(f, Name::ContentLength));
                    assert(length_is(f, n as nat)) by {
                    assert forall|i: int| 0 <= i < f.len() && (#[trigger] f[i]).name is ContentLength implies line_is(f[i].value, n as nat) by {
                        assert(f[i] == field(self.lines()[i]));
                        assert(self.lines()[i].0.same(header::CONTENT_LENGTH));
                        assert(i == k);
                    }
                    }
                }
                Some(n)
            }
            None => {
                proof {
                    let f = self@.fields;
                    assert forall|i: int| 0 <= i < f.len() implies !((#[trigger] f[i]).name is ContentLength) by { assert(f[i] == field(self.lines()[i])); }
                }
                None
            }
        };

        let has_chunked = self.has(header::TRANSFER_ENCODING, &chunked_bytes());
        proof { chunked_is_final(self.lines()); }

        // https://www.rfc-editor.org/rfc/rfc9112#section-6.1
        // A sender MUST NOT send a Content-Length header field in any message
        // that contains a Transfer-Encoding header field.
        if has_chunked && content_length.is_some() {
            return Err(Error::ConflictingBodyHeaders);
        }

        let req_body_header = has_chunked || content_length.is_some();

        let body_mode = if has_chunked {
            BodyWriter::new_chunked()
        } else if let Some(n) = content_length {
            BodyWriter::new_sized(n)
        } else {
            wanted_mode
        };

        // [fix F7: undisclosed]
        if v == Version::HTTP_10 && body_mode.is_chunked() {
            return Err(Error::TransferEncodingInHttp10);
        }

        proof {
            if has_chunked {
                assert(fresh(body_mode, Framing::Chunked) && request_declares(self@, Framing::Chunked));
            } else if let Some(n) = content_length {
                assert(fresh(body_mode, Framing::Length(n as nat)) && request_declares(self@, Framing::Length(n as nat)));
            }
        }

        Ok(RequestInfo {
            body_mode,
            req_host_header,
            req_auth_header,
            req_body_header,
        })
    }

    /// What `analyze` finds: the body mode is the one the headers declare, or, when they declare none, the one
    /// wanted, for which a header is still to be added.
    pub open spec fn settles(self, i: RequestInfo) -> bool {
        &&& i.body_mode.mode is Chunked ==> self@.version is V11
        &&& if i.req_body_header {
            exists|f: Framing| #[trigger] fresh(i.body_mode, f) && request_declares(self@, f)
        } else {
            &&& !fields::has(self@.fields, Name::ContentLength) && !fields::has(self@.fields, Name::TransferEncoding)
            &&& fresh(i.body_mode, if i.body_mode.mode is None { Framing::Empty } else { Framing::Chunked })
        }
    }

    // ---- the request line ----

    /// `write!(w, "{} {} {:?}\r\n", method, RequestTarget { origin, target }, version)` of `prelude`.
    // [port, T9] formatted into a buffer first
    // [port, T7]
    pub fn prelude(&self, absolute_form: bool) -> Vec<u8>
        requires self.request.method == Method::CONNECT ==> self.request.uri.authority is Some,
    {
        let r = &self.request;
        let mut out = r.method.text();
        out.push(b' ');

        if r.method == Method::CONNECT {
            append(&mut out, r.uri.authority.as_ref().unwrap().as_slice());
        } else {
            if absolute_form {
                self.absolute_form_origin(&mut out);
            }
            match &r.uri.path_and_query {
                Some(p) => {
                    if p.len() > 0 && p[0] == b'?' {
                        out.push(b'/');
                    }
                    append(&mut out, p.as_slice());
                }
                None => out.push(b'/'),
            }
        }

        append(&mut out, &[b' ', b'H', b'T', b'T', b'P', b'/', b'1', b'.']);
        out.push(if r.version == Version::HTTP_10 { b'0' } else { b'1' });
        append(&mut out, &[b'\r', b'\n']);
        out
    }

    // [port, T7] [port, T9]
    fn absolute_form_origin(&self, out: &mut Vec<u8>) {
        let uri = self.uri();
        let Some(https) = uri.https else { return };
        // Not authority(): the userinfo must not end up in the request line.
        let Some(host) = &uri.host else { return };
        append(out, &[b'h', b't', b't', b'p']);
        if https {
            out.push(b's');
        }
        append(out, &[b':', b'/', b'/']);
        append(out, host.as_slice());
        if let Some(port) = uri.port {
            if port != default_port(https) {
                out.push(b':');
                append(out, decimal_text(port).as_slice());
            }
        }
    }
}

/// A writer nothing was written with, for a body framed by `f`.
/// No field says what body follows.
pub open spec fn declares_nothing(f: Fields) -> bool { !fields::has(f, Name::ContentLength) && !fields::has(f, Name::TransferEncoding) }

pub open spec fn fresh(w: BodyWriter, f: Framing) -> bool { w.stands(f, Seq::empty(), 0) && (w.mode matches SenderMode::Sized(n) ==> f == Framing::Length(n as nat)) }

pub struct RequestInfo {
    pub body_mode: BodyWriter,
    pub req_host_header: bool,
    pub req_auth_header: bool,
    pub req_body_header: bool,
}

// [port, T7] `SchemeExt::default_port`
pub fn default_port(https: bool) -> (r: u16)
    ensures r == if https { 443u16 } else { 80u16 },
{
    if https { 443 } else { 80 }
}

// [port, T9]
pub fn append(out: &mut Vec<u8>, b: &[u8])
    ensures out@ == old(out)@ + b@,
{
    let mut i: usize = 0;
    while i < b.len()
        invariant i <= b@.len(), out@ == old(out)@ + b@.take(i as int),
        decreases b@.len() - i,
    {
        out.push(b[i]);
        i += 1;
        proof { assert(b@.take(i as int) =~= b@.take(i - 1).push(b@[i - 1])); }
    }
    proof { assert(b@.take(i as int) =~= b@); }
}

// [port, T9]
pub fn decimal_text(n: u16) -> (r: Vec<u8>)
    ensures r@ == digits(n as nat),
    decreases n,
{
    let mut v = if n >= 10 { decimal_text(n / 10) } else { Vec::new() };
    v.push(b'0' + (n % 10) as u8);
    v
}

// [port, T7] `HeaderName::clone`, for the names that have no text
fn copy_key(k: &HeaderName) -> (r: HeaderName)
    requires !(k is Other),
    ensures r == *k,
{
    match k {
        HeaderName::CONTENT_LENGTH => HeaderName::CONTENT_LENGTH,
        HeaderName::TRANSFER_ENCODING => HeaderName::TRANSFER_ENCODING,
        HeaderName::CONNECTION => HeaderName::CONNECTION,
        HeaderName::LOCATION => HeaderName::LOCATION,
        HeaderName::HOST => HeaderName::HOST,
        HeaderName::AUTHORIZATION => HeaderName::AUTHORIZATION,
        HeaderName::COOKIE => HeaderName::COOKIE,
        HeaderName::EXPECT => HeaderName::EXPECT,
        HeaderName::Other(_) => unreachable!(),
    }
}

// ---- facts about the lines ----

pub proof fn lists_parts(a: Fields, b: Fields, n: Name, t: Bytes)
    ensures lists(a + b, n, t) == (lists(a, n, t) || lists(b, n, t)),
{
    let c = a + b;
    if lists(a, n, t) {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).name == n && line_lists(a[i].value, t);
        assert(c[i] == a[i]);
    }
    if lists(b, n, t) {
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).name == n && line_lists(b[i].value, t);
        assert(c[a.len() + i] == b[i]);
    }
    if lists(c, n, t) {
        let i = choose|i: int| 0 <= i < c.len() && (#[trigger] c[i]).name == n && line_lists(c[i].value, t);
        if i < a.len() { assert(a[i] == c[i]); } else { assert(b[i - a.len()] == c[i]); }
    }
}

/// When every Transfer-Encoding line ends in chunked, so does the list; and `chunked` is listed if there is a line.
pub proof fn chunked_is_final(v: Seq<Line>)
    requires lines_ok(v),
    ensures
        fields::has(view_of(v), Name::TransferEncoding) ==> fields::final_chunked(view_of(v)),
        fields::has(view_of(v), Name::TransferEncoding) == lists(view_of(v), Name::TransferEncoding, chunked_token()),
    decreases v.len(),
{
    let f = view_of(v);
    if v.len() > 0 {
        let p = v.drop_last();
        assert(view_of(p) =~= f.drop_last());
        assert(f.last() == field(v.last()));
        assert forall|i: int| 0 <= i < p.len() implies line_ok(#[trigger] p[i]) by { assert(p[i] == v[i]); }
        chunked_is_final(p);
        if v.last().0@ is TransferEncoding {
            assert(line_ok(v[v.len() - 1]));
            last_is_listed(split(v.last().1@));
            assert(line_lists(f[f.len() - 1].value, chunked_token()));
        } else if fields::has(f, Name::TransferEncoding) {
            let i = choose|i: int| 0 <= i < f.len() && (#[trigger] f[i]).name is TransferEncoding;
            assert(f.drop_last()[i] == f[i]);
            let j = choose|j: int| 0 <= j < f.drop_last().len() && (#[trigger] f.drop_last()[j]).name is TransferEncoding && line_lists(f.drop_last()[j].value, chunked_token());
            assert(f[j] == f.drop_last()[j]);
        }
    }
}

proof fn last_is_listed(es: Seq<Bytes>)
    requires last_of(es) is Some,
    ensures exists|i: int| 0 <= i < es.len() && trim(#[trigger] es[i]) == last_of(es).unwrap(),
    decreases es.len(),
{
    if trim(es.last()).len() > 0 { assert(trim(es[es.len() - 1]) == last_of(es).unwrap()); } else {
        last_is_listed(es.drop_last());
        let i = choose|i: int| 0 <= i < es.drop_last().len() && trim(#[trigger] es.drop_last()[i]) == last_of(es).unwrap();
        assert(es[i] == es.drop_last()[i]);
    }
}

/// A line that is one number has no comma, so its one element is the number.
pub proof fn number_line(v: Bytes, n: nat)
    requires number(v) == Some(n),
    ensures line_is(v, n),
{
    assert forall|i: int| 0 <= i < v.len() implies #[trigger] v[i] != 0x2c by {
        if v[i] == 0x2c { kept_by_trim(v, i); }
    }
    whole_line(v);
}

proof fn kept_by_trim(v: Bytes, i: int)
    requires 0 <= i < v.len(), !is_ows(v[i]),
    ensures exists|j: int| 0 <= j < trim(v).len() && #[trigger] trim(v)[j] == v[i],
{
    let k = kept_by_start(v, i);
    kept_by_end(trim_start(v), k);
    assert(trim(v)[k] == v[i]);
}

proof fn kept_by_start(v: Bytes, i: int) -> (j: int)
    requires 0 <= i < v.len(), !is_ows(v[i]),
    ensures 0 <= j < trim_start(v).len(), trim_start(v)[j] == v[i],
    decreases v.len(),
{
    if is_ows(v[0]) { kept_by_start(v.drop_first(), i - 1) } else { i }
}

proof fn kept_by_end(v: Bytes, i: int)
    requires 0 <= i < v.len(), !is_ows(v[i]),
    ensures i < trim_end(v).len(), trim_end(v)[i] == v[i],
    decreases v.len(),
{
    if is_ows(v.last()) { kept_by_end(v.drop_last(), i); }
}

/// A token's line has the token as its one element.
pub proof fn one_token(v: Bytes)
    requires v == chunked_token() || v == close_token(),
    ensures split(v) == seq![v], trim(v) == v,
{
    whole_line(v);
    assert(!is_ows(v[0]) && !is_ows(v.last()));
}

proof fn whole_line(v: Bytes)
    requires forall|i: int| 0 <= i < v.len() ==> #[trigger] v[i] != 0x2c,
    ensures split(v) == seq![v],
    decreases v.len(),
{
    if v.len() > 0 {
        whole_line(v.drop_last());
        assert(v.drop_last().push(v.last()) =~= v);
        assert(split(v) =~= seq![v]);
    } else {
        assert(v =~= Seq::empty());
        assert(split(v) =~= seq![v]);
    }
}

/// The header `analyze` leaves to be added is the only one of its kind, so it declares the body.
pub proof fn added_header(a: AmendedRequest, b: AmendedRequest, l: Line, w: BodyWriter)
    requires
        b.request == a.request, b.headers@ == a.headers@.push(l),
        !fields::has(a@.fields, Name::ContentLength), !fields::has(a@.fields, Name::TransferEncoding),
        w.mode is Chunked, a@.version is V11, l.0@ is TransferEncoding, l.1@ == chunked_token(), lines_ok(b.lines()),
    ensures request_declares(b@, Framing::Chunked),
{
    let k = a.headers@.len() as int;
    assert(b.lines()[k] == l);
    assert(b@.fields[k] == field(l));
    chunked_is_final(b.lines());
}

/// Host and Authorization lines declare nothing.
pub proof fn other_header(a: AmendedRequest, b: AmendedRequest, l: Line)
    requires b.request == a.request, b.headers@ == a.headers@.push(l), l.0@ is Other, well_named(l.0), lines_ok(a.lines()),
    ensures
        lines_ok(b.lines()),
        fields::has(b@.fields, Name::ContentLength) == fields::has(a@.fields, Name::ContentLength),
        fields::has(b@.fields, Name::TransferEncoding) == fields::has(a@.fields, Name::TransferEncoding),
        forall|f: Framing| #[trigger] request_declares(a@, f) ==> request_declares(b@, f),
{
    hide(well_named);
    assert(line_ok(l));
    let k = a.headers@.len() as int;
    let (x, y) = (a.lines(), b.lines());
    let (f, g) = (a@.fields, b@.fields);
    assert forall|i: int| 0 <= i < y.len() implies (#[trigger] y[i]) == if i < k { x[i] } else if i == k { l } else { x[i - 1] } by {}
    assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i]) == if i < k { f[i] } else if i == k { field(l) } else { f[i - 1] } by { assert(g[i] == field(y[i])); }
    assert forall|i: int| 0 <= i < f.len() implies (#[trigger] f[i]) == if i < k { g[i] } else { g[i + 1] } by {}
    assert forall|n: Name| !(n is Other) implies fields::has(g, n) == fields::has(f, n) by {
        if fields::has(f, n) { let i = choose|i: int| 0 <= i < f.len() && (#[trigger] f[i]).name == n; assert(g[if i < k { i } else { i + 1 }].name == n); }
        if fields::has(g, n) { let i = choose|i: int| 0 <= i < g.len() && (#[trigger] g[i]).name == n; assert(f[if i < k { i } else { i - 1 }].name == n); }
    }
    chunked_is_final(x);
    chunked_is_final(y);
}

} // verus!
