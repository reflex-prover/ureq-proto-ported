//! Where a message ends, and whether the connection outlives it: RFC 9112 sections 6.1, 6.3 and 9.3. The rules
//! are stated for responses (what a client reads) and requests (what a server reads, and what a client must send).
use vstd::prelude::*;
use super::fields::*;
use super::chunked::{decode, settled, Pos};

verus! {

pub enum Version { V10, V11 }

/// The request methods the framing rules tell apart.
pub enum Method { Head, Connect, Other }

pub struct Req {
    pub method: Method,
    pub version: Version,
    pub fields: Fields,
}

pub struct Head {
    pub version: Version,
    pub status: nat,
    pub fields: Fields,
}

pub enum Framing {
    /// The message ends with its head.
    Empty,
    Length(nat),
    Chunked,
    /// The body is everything up to the close of the connection.
    UntilClose,
}

pub open spec fn informational(status: nat) -> bool { 100 <= status <= 199 }
pub open spec fn successful(status: nat) -> bool { 200 <= status <= 299 }
pub open spec fn redirection(status: nat) -> bool { 300 <= status <= 399 }

/// RFC 9110 section 15.2: a 1xx is interim, a final response follows. 101 is the exception: the connection
/// leaves HTTP/1.1 after it (section 7.8), so no other response follows.
pub open spec fn interim(status: nat) -> bool { informational(status) && status != 101 }

/// Section 9.3.6 of RFC 9110: a 2xx to CONNECT turns the connection into a tunnel.
pub open spec fn tunnel(m: Method, status: nat) -> bool { m is Connect && successful(status) }

/// Section 6.3 items 1 and 2: responses that end with their head whatever their fields say.
pub open spec fn bodiless(m: Method, status: nat) -> bool {
    m is Head || informational(status) || status == 204 || status == 304 || tunnel(m, status)
}

/// Section 6.3 items 3 to 6 and 8, for a response: Transfer-Encoding overrides Content-Length, and frames the
/// body only when chunked is the final coding. Section 6.1: in an HTTP/1.0 message Transfer-Encoding makes the
/// framing faulty "even if a Content-Length is present", so neither field delimits the body.
/// An invalid Content-Length without Transfer-Encoding declares nothing: no `f` holds, the message is an error.
pub open spec fn declares(h: Head, f: Framing) -> bool {
    if has(h.fields, Name::TransferEncoding) {
        f == if h.version is V11 && final_chunked(h.fields) { Framing::Chunked } else { Framing::UntilClose }
    } else if has(h.fields, Name::ContentLength) {
        f matches Framing::Length(n) && length_is(h.fields, n)
    } else {
        f is UntilClose
    }
}

/// The framing of a response to a request with method `m`. With `forced` the caller has asked to read a body
/// that items 1 and 2 rule out (`force_recv_body`); then the fields decide, and a response that declares no
/// length still has none.
pub open spec fn framed(m: Method, forced: bool, h: Head, f: Framing) -> bool {
    if !bodiless(m, h.status) { declares(h, f) }
    else if !forced { f is Empty }
    else { declares(h, f) && !(f is UntilClose) || f is Empty && declares(h, Framing::UntilClose) }
}

/// Section 6.3 items 3 to 7, for a request. A request whose Transfer-Encoding does not end in chunked, or that
/// is HTTP/1.0 with one, has no reliable length: no `f` holds.
pub open spec fn request_declares(r: Req, f: Framing) -> bool {
    if has(r.fields, Name::TransferEncoding) {
        r.version is V11 && final_chunked(r.fields) && f is Chunked
    } else if has(r.fields, Name::ContentLength) {
        f matches Framing::Length(n) && length_is(r.fields, n)
    } else {
        f is Empty
    }
}

/// The octets `raw` after the head are a prefix of the message's body, ending where a reader can stop.
pub open spec fn within(f: Framing, raw: Bytes) -> bool {
    match f {
        Framing::Empty => raw.len() == 0,
        Framing::Length(n) => raw.len() <= n,
        Framing::Chunked => settled(decode(raw).pos),
        Framing::UntilClose => true,
    }
}

/// The content those octets carry.
pub open spec fn content_of(f: Framing, raw: Bytes) -> Bytes {
    match f {
        Framing::Chunked => decode(raw).out,
        _ => raw,
    }
}

/// The message is complete: it has a self-defined length and all of it is there.
pub open spec fn complete(f: Framing, raw: Bytes) -> bool {
    match f {
        Framing::Empty => raw.len() == 0,
        Framing::Length(n) => raw.len() == n,
        Framing::Chunked => decode(raw).pos is End,
        Framing::UntilClose => false,
    }
}

/// Section 9.3, first four items, for the connection a response arrived on. The version and options are those of
/// the most recently received message, the final response.
pub open spec fn persists(r: Req, h: Head) -> bool {
    // a client that sent "close" MUST NOT send further requests on the connection (section 9.6)
    &&& !lists(r.fields, Name::Connection, close_token())
    &&& !lists(h.fields, Name::Connection, close_token())
    &&& h.version is V11 || lists(h.fields, Name::Connection, keep_alive_token())
    // the server reads the same section for the request, and closes after answering a 1.0 request without keep-alive
    &&& r.version is V11 || lists(r.fields, Name::Connection, keep_alive_token())
    // section 6.1: "and close the connection after processing the message"
    &&& !(h.version is V10 && has(h.fields, Name::TransferEncoding))
    // the connection no longer speaks HTTP/1.1
    &&& h.status != 101 && !tunnel(r.method, h.status)
}

/// A response's framing is unique.
pub proof fn framed_unique(m: Method, forced: bool, h: Head, f: Framing, g: Framing)
    requires framed(m, forced, h, f), framed(m, forced, h, g),
    ensures f == g,
{
    if let Framing::Length(a) = f {
        if let Framing::Length(b) = g { length_unique(h.fields, a, b); }
    }
}

pub proof fn request_framing_unique(r: Req, f: Framing, g: Framing)
    requires request_declares(r, f), request_declares(r, g),
    ensures f == g,
{
    if let Framing::Length(a) = f {
        if let Framing::Length(b) = g { length_unique(r.fields, a, b); }
    }
}

/// Reading a little more only adds to the content.
pub proof fn content_grows(f: Framing, a: Bytes, b: Bytes)
    requires within(f, a), within(f, a + b),
    ensures
        content_of(f, a).len() <= content_of(f, a + b).len(),
        content_of(f, a + b).take(content_of(f, a).len() as int) == content_of(f, a),
        content_of(f, a + b) == content_of(f, a) + content_of(f, a + b).skip(content_of(f, a).len() as int),
        complete(f, a) ==> b.len() == 0,
{
    let x = content_of(f, a);
    let y = content_of(f, a + b);
    if f is Chunked {
        super::chunked::read_append(Pos::Size, a, b);
        let d = super::chunked::read(decode(a).pos, b).out;
        assert(y == x + d);
    } else {
        assert(y == x + b);
    }
    assert(y.take(x.len() as int) =~= x);
    assert(y =~= x + y.skip(x.len() as int));
}

} // verus!
