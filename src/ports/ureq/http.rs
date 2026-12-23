//! [port, T7] The parts of the `http` crate the client uses, as plain data. A header map is the list of its lines, in
//! the order they were added. `scripts/ureq/diff.rs` converts from the real types.
use vstd::prelude::*;
use crate::protocol::Http1::fields::{other_lines, same_token, Bytes, Field, Fields, Name};
use crate::protocol::Http1::framing::{self, Head};
use super::ext::compare_lowercase_ascii;

verus! {

#[allow(non_camel_case_types)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Structural)]
pub enum Version { HTTP_10, HTTP_11 }

impl Version {
    pub open spec fn view(self) -> framing::Version {
        match self { Version::HTTP_10 => framing::Version::V10, Version::HTTP_11 => framing::Version::V11 }
    }
}

/// A method; `Extension` holds the octets of any other name, up to eight of them, the first in the lowest octet.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Structural)]
pub enum Method { GET, HEAD, POST, PUT, DELETE, CONNECT, OPTIONS, TRACE, PATCH, QUERY, Extension(u64) }

impl Method {
    pub open spec fn view(self) -> framing::Method {
        match self { Method::HEAD => framing::Method::Head, Method::CONNECT => framing::Method::Connect, _ => framing::Method::Other }
    }
}

impl Method {
    /// `as_str`
    pub fn text(&self) -> Vec<u8> {
        match self {
            Method::GET => HeaderValue::from_slice(&[b'G', b'E', b'T']).0,
            Method::HEAD => HeaderValue::from_slice(&[b'H', b'E', b'A', b'D']).0,
            Method::POST => HeaderValue::from_slice(&[b'P', b'O', b'S', b'T']).0,
            Method::PUT => HeaderValue::from_slice(&[b'P', b'U', b'T']).0,
            Method::DELETE => HeaderValue::from_slice(&[b'D', b'E', b'L', b'E', b'T', b'E']).0,
            Method::CONNECT => HeaderValue::from_slice(&[b'C', b'O', b'N', b'N', b'E', b'C', b'T']).0,
            Method::OPTIONS => HeaderValue::from_slice(&[b'O', b'P', b'T', b'I', b'O', b'N', b'S']).0,
            Method::TRACE => HeaderValue::from_slice(&[b'T', b'R', b'A', b'C', b'E']).0,
            Method::PATCH => HeaderValue::from_slice(&[b'P', b'A', b'T', b'C', b'H']).0,
            Method::QUERY => HeaderValue::from_slice(&[b'Q', b'U', b'E', b'R', b'Y']).0,
            Method::Extension(octets) => {
                let mut out = Vec::new();
                let mut rest = *octets;
                while rest > 0
                    decreases rest,
                {
                    out.push((rest % 256) as u8);
                    rest = rest / 256;
                }
                out
            }
        }
    }
}

/// `100..=999`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Structural)]
pub struct StatusCode(pub u16);

impl StatusCode {
    pub const CONTINUE: StatusCode = StatusCode(100);
    pub const SWITCHING_PROTOCOLS: StatusCode = StatusCode(101);
    pub const MOVED_PERMANENTLY: StatusCode = StatusCode(301);
    pub const FOUND: StatusCode = StatusCode(302);
    pub const NOT_MODIFIED: StatusCode = StatusCode(304);
    pub const TEMPORARY_REDIRECT: StatusCode = StatusCode(307);
    pub const PERMANENT_REDIRECT: StatusCode = StatusCode(308);

    pub open spec fn view(self) -> nat { self.0 as nat }

    pub fn as_u16(&self) -> (r: u16) ensures r == self@ { self.0 }
    pub fn is_informational(&self) -> (r: bool) ensures r == framing::informational(self@) { 100 <= self.0 && self.0 <= 199 }
    pub fn is_success(&self) -> (r: bool) ensures r == framing::successful(self@) { 200 <= self.0 && self.0 <= 299 }
    pub fn is_redirection(&self) -> (r: bool) ensures r == framing::redirection(self@) { 300 <= self.0 && self.0 <= 399 }
}

/// A field name: those the client looks up, and any other by its text.
#[allow(non_camel_case_types)]
#[derive(Debug)]
pub enum HeaderName {
    CONTENT_LENGTH, TRANSFER_ENCODING, CONNECTION, LOCATION, HOST, AUTHORIZATION, COOKIE, EXPECT,
    Other(Vec<u8>),
}

pub mod header { pub use super::HeaderName::*; }

impl HeaderName {
    pub open spec fn view(self) -> Name {
        match self {
            HeaderName::CONTENT_LENGTH => Name::ContentLength,
            HeaderName::TRANSFER_ENCODING => Name::TransferEncoding,
            HeaderName::CONNECTION => Name::Connection,
            HeaderName::LOCATION => Name::Location,
            _ => Name::Other,
        }
    }

    /// The same looked-up name. `key` is never `Other`.
    pub open spec fn same(self, key: HeaderName) -> bool {
        match key {
            HeaderName::CONTENT_LENGTH => self is CONTENT_LENGTH,
            HeaderName::TRANSFER_ENCODING => self is TRANSFER_ENCODING,
            HeaderName::CONNECTION => self is CONNECTION,
            HeaderName::LOCATION => self is LOCATION,
            HeaderName::HOST => self is HOST,
            HeaderName::AUTHORIZATION => self is AUTHORIZATION,
            HeaderName::COOKIE => self is COOKIE,
            HeaderName::EXPECT => self is EXPECT,
            HeaderName::Other(_) => false,
        }
    }

    /// `HeaderName::from_bytes`, for a name that is a token: only its length can still be wrong.
    pub fn from_bytes(name: &[u8]) -> (r: Option<HeaderName>)
        ensures r matches Some(n) ==> n@ == name_of(name@) && well_named(n),
    {
        proof { octets_of_names(); }
        if name.len() == 0 || name.len() > 65535 { return None; }
        let r = if compare_lowercase_ascii(name, &[b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b'l', b'e', b'n', b'g', b't', b'h']) {
            HeaderName::CONTENT_LENGTH
        } else if compare_lowercase_ascii(name, &[b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'g']) {
            HeaderName::TRANSFER_ENCODING
        } else if compare_lowercase_ascii(name, &[b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n']) {
            HeaderName::CONNECTION
        } else if compare_lowercase_ascii(name, &[b'l', b'o', b'c', b'a', b't', b'i', b'o', b'n']) {
            HeaderName::LOCATION
        } else if compare_lowercase_ascii(name, &[b'h', b'o', b's', b't']) {
            HeaderName::HOST
        } else if compare_lowercase_ascii(name, &[b'a', b'u', b't', b'h', b'o', b'r', b'i', b'z', b'a', b't', b'i', b'o', b'n']) {
            HeaderName::AUTHORIZATION
        } else if compare_lowercase_ascii(name, &[b'c', b'o', b'o', b'k', b'i', b'e']) {
            HeaderName::COOKIE
        } else if compare_lowercase_ascii(name, &[b'e', b'x', b'p', b'e', b'c', b't']) {
            HeaderName::EXPECT
        } else {
            HeaderName::Other(HeaderValue::from_slice(name).0)
        };
        Some(r)
    }

    /// `as_str`
    pub fn text(&self) -> HeaderValue {
        match self {
            HeaderName::CONTENT_LENGTH => HeaderValue::from_slice(&[b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b'l', b'e', b'n', b'g', b't', b'h']),
            HeaderName::TRANSFER_ENCODING => HeaderValue::from_slice(&[b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'g']),
            HeaderName::CONNECTION => HeaderValue::from_slice(&[b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n']),
            HeaderName::LOCATION => HeaderValue::from_slice(&[b'l', b'o', b'c', b'a', b't', b'i', b'o', b'n']),
            HeaderName::HOST => HeaderValue::from_slice(&[b'h', b'o', b's', b't']),
            HeaderName::AUTHORIZATION => HeaderValue::from_slice(&[b'a', b'u', b't', b'h', b'o', b'r', b'i', b'z', b'a', b't', b'i', b'o', b'n']),
            HeaderName::COOKIE => HeaderValue::from_slice(&[b'c', b'o', b'o', b'k', b'i', b'e']),
            HeaderName::EXPECT => HeaderValue::from_slice(&[b'e', b'x', b'p', b'e', b'c', b't']),
            HeaderName::Other(v) => HeaderValue::from_slice(v.as_slice()),
        }
    }

    pub fn is(&self, key: &HeaderName) -> (r: bool)
        ensures r == self.same(*key),
    {
        match key {
            HeaderName::CONTENT_LENGTH => matches!(self, HeaderName::CONTENT_LENGTH),
            HeaderName::TRANSFER_ENCODING => matches!(self, HeaderName::TRANSFER_ENCODING),
            HeaderName::CONNECTION => matches!(self, HeaderName::CONNECTION),
            HeaderName::LOCATION => matches!(self, HeaderName::LOCATION),
            HeaderName::HOST => matches!(self, HeaderName::HOST),
            HeaderName::AUTHORIZATION => matches!(self, HeaderName::AUTHORIZATION),
            HeaderName::COOKIE => matches!(self, HeaderName::COOKIE),
            HeaderName::EXPECT => matches!(self, HeaderName::EXPECT),
            HeaderName::Other(_) => false,
        }
    }
}

/// Field names are case-insensitive (RFC 9110 section 5.1). These are the names the rules read.
pub open spec fn content_length_name() -> Bytes { seq![0x63u8, 0x6f, 0x6e, 0x74, 0x65, 0x6e, 0x74, 0x2d, 0x6c, 0x65, 0x6e, 0x67, 0x74, 0x68] }
pub open spec fn transfer_encoding_name() -> Bytes { seq![0x74u8, 0x72, 0x61, 0x6e, 0x73, 0x66, 0x65, 0x72, 0x2d, 0x65, 0x6e, 0x63, 0x6f, 0x64, 0x69, 0x6e, 0x67] }
pub open spec fn connection_name() -> Bytes { seq![0x63u8, 0x6f, 0x6e, 0x6e, 0x65, 0x63, 0x74, 0x69, 0x6f, 0x6e] }
pub open spec fn location_name() -> Bytes { seq![0x6cu8, 0x6f, 0x63, 0x61, 0x74, 0x69, 0x6f, 0x6e] }

pub open spec fn name_of(b: Bytes) -> Name {
    if same_token(b, content_length_name()) { Name::ContentLength }
    else if same_token(b, transfer_encoding_name()) { Name::TransferEncoding }
    else if same_token(b, connection_name()) { Name::Connection }
    else if same_token(b, location_name()) { Name::Location }
    else { Name::Other }
}

pub open spec fn host_name() -> Bytes { seq![0x68u8, 0x6f, 0x73, 0x74] }
pub open spec fn authorization_name() -> Bytes { seq![0x61u8, 0x75, 0x74, 0x68, 0x6f, 0x72, 0x69, 0x7a, 0x61, 0x74, 0x69, 0x6f, 0x6e] }
pub open spec fn cookie_name() -> Bytes { seq![0x63u8, 0x6f, 0x6f, 0x6b, 0x69, 0x65] }
pub open spec fn expect_name() -> Bytes { seq![0x65u8, 0x78, 0x70, 0x65, 0x63, 0x74] }

/// A name `HeaderName` has a variant for.
pub open spec fn reserved(b: Bytes) -> bool {
    ||| same_token(b, content_length_name()) || same_token(b, transfer_encoding_name())
    ||| same_token(b, connection_name()) || same_token(b, location_name())
    ||| same_token(b, host_name()) || same_token(b, authorization_name())
    ||| same_token(b, cookie_name()) || same_token(b, expect_name())
}

/// As the type of the `http` crate keeps it: a name that has a variant is never held as text.
pub open spec fn well_named(n: HeaderName) -> bool { n matches HeaderName::Other(v) ==> !reserved(v@) }

proof fn octets_of_names()
    ensures
        [b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b'l', b'e', b'n', b'g', b't', b'h']@ == content_length_name(),
        [b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'g']@ == transfer_encoding_name(),
        [b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n']@ == connection_name(),
        [b'l', b'o', b'c', b'a', b't', b'i', b'o', b'n']@ == location_name(),
        [b'h', b'o', b's', b't']@ == host_name(),
        [b'a', b'u', b't', b'h', b'o', b'r', b'i', b'z', b'a', b't', b'i', b'o', b'n']@ == authorization_name(),
        [b'c', b'o', b'o', b'k', b'i', b'e']@ == cookie_name(),
        [b'e', b'x', b'p', b'e', b'c', b't']@ == expect_name(),
{
    assert([b'c', b'o', b'n', b't', b'e', b'n', b't', b'-', b'l', b'e', b'n', b'g', b't', b'h']@ =~= content_length_name());
    assert([b't', b'r', b'a', b'n', b's', b'f', b'e', b'r', b'-', b'e', b'n', b'c', b'o', b'd', b'i', b'n', b'g']@ =~= transfer_encoding_name());
    assert([b'c', b'o', b'n', b'n', b'e', b'c', b't', b'i', b'o', b'n']@ =~= connection_name());
    assert([b'l', b'o', b'c', b'a', b't', b'i', b'o', b'n']@ =~= location_name());
    assert([b'h', b'o', b's', b't']@ =~= host_name());
    assert([b'a', b'u', b't', b'h', b'o', b'r', b'i', b'z', b'a', b't', b'i', b'o', b'n']@ =~= authorization_name());
    assert([b'c', b'o', b'o', b'k', b'i', b'e']@ =~= cookie_name());
    assert([b'e', b'x', b'p', b'e', b'c', b't']@ =~= expect_name());
}

#[derive(Debug)]
pub struct HeaderValue(pub Vec<u8>);

impl HeaderValue {
    pub open spec fn view(self) -> Bytes { self.0@ }

    pub fn as_bytes(&self) -> (r: &[u8]) ensures r@ == self@ { self.0.as_slice() }

    pub fn is_empty(&self) -> (r: bool) ensures r == (self@.len() == 0) { self.0.len() == 0 }

    pub fn from_slice(b: &[u8]) -> (r: HeaderValue) ensures r@ == b@ {
        let mut v: Vec<u8> = Vec::with_capacity(b.len());
        let mut i: usize = 0;
        while i < b.len()
            invariant i <= b@.len(), v@ == b@.take(i as int),
            decreases b@.len() - i,
        {
            v.push(b[i]);
            i += 1;
            proof { assert(v@ =~= b@.take(i as int)); }
        }
        proof { assert(v@ =~= b@); }
        HeaderValue(v)
    }

    pub fn clone(&self) -> (r: HeaderValue) ensures r@ == self@ { Self::from_slice(self.as_bytes()) }

    /// Whether `to_str` succeeds: visible ASCII, SP and HTAB only.
    pub fn is_str(&self) -> bool {
        let mut i: usize = 0;
        while i < self.0.len()
            invariant i <= self.0@.len(),
            decreases self.0@.len() - i,
        {
            let b = self.0[i];
            if !(b == b'\t' || 32 <= b && b < 127) { return false; }
            i += 1;
        }
        true
    }
}

pub type Line = (HeaderName, HeaderValue);

pub open spec fn field(l: Line) -> Field { Field { name: l.0@, value: l.1@ } }
pub open spec fn fields(v: Seq<Line>) -> Fields { v.map_values(|l: Line| field(l)) }

pub struct HeaderMap(pub Vec<Line>);

impl HeaderMap {
    pub open spec fn view(self) -> Fields { fields(self.0@) }

    pub fn new() -> (r: HeaderMap) ensures r@ == Fields::empty(), r.0@.len() == 0 {
        let r = HeaderMap(Vec::new());
        proof { assert(r@ =~= Fields::empty()); }
        r
    }

    /// `get_all(key).iter().next_back()`.
    pub fn last(&self, key: &HeaderName) -> (r: Option<&HeaderValue>)
        requires key@ == Name::Location, key is LOCATION,
        ensures (match r { Some(v) => Some(v@), None => None }) == crate::protocol::Http1::fields::last_line(self@, Name::Location),
    {
        let mut i = self.0.len();
        proof { assert(self@.take(i as int) =~= self@); }
        while i > 0
            invariant
                i <= self.0@.len(), key is LOCATION,
                crate::protocol::Http1::fields::last_line(self@.take(i as int), Name::Location)
                    == crate::protocol::Http1::fields::last_line(self@, Name::Location),
            decreases i,
        {
            i -= 1;
            proof {
                let t = self@.take(i + 1);
                assert(t.drop_last() =~= self@.take(i as int));
                assert(t.last() == field(self.0@[i as int]));
            }
            if self.0[i].0.is(key) { return Some(&self.0[i].1); }
        }
        None
    }

    /// `insert`: every line with the name goes, and the new one is added.
    pub fn insert(&mut self, key: HeaderName, value: HeaderValue)
        requires key is CONNECTION,
        ensures
            crate::protocol::Http1::fields::last_line(self@, Name::Location)
                == crate::protocol::Http1::fields::last_line(old(self)@, Name::Location),
            other_lines(self@, Name::Connection) == other_lines(old(self)@, Name::Connection),
            self@.len() > 0, self@.last() == (Field { name: Name::Connection, value: value@ }),
    {
        self.remove(&key);
        let ghost before = self@;
        self.0.push((key, value));
        proof {
            assert(self@.drop_last() =~= before);
            others_kept(old(self).0@);
        }
    }

    pub fn remove(&mut self, key: &HeaderName)
        ensures
            forall|i: int| 0 <= i < self.0@.len() ==> old(self).0@.contains(#[trigger] self.0@[i]),
            !(key is LOCATION) ==> crate::protocol::Http1::fields::last_line(self@, Name::Location)
                == crate::protocol::Http1::fields::last_line(old(self)@, Name::Location),
            forall|i: int| 0 <= i < self.0@.len() ==> !(#[trigger] self.0@[i]).0.same(*key),
            self.0@ == without(old(self).0@, *key),
    {
        let ghost all = old(self)@;
        let ghost v0 = old(self).0@;
        let ghost mut k: int = 0;
        let mut i: usize = 0;
        proof { assert(without(v0.take(0), *key) + v0.skip(0) =~= v0); }
        while i < self.0.len()
            invariant
                i <= self.0@.len(), 0 <= k <= v0.len(), v0 == old(self).0@,
                self.0@ == without(v0.take(k), *key) + v0.skip(k), i == without(v0.take(k), *key).len(),
                forall|i: int| 0 <= i < self.0@.len() ==> old(self).0@.contains(#[trigger] self.0@[i]),
                forall|j: int| 0 <= j < i ==> !(#[trigger] self.0@[j]).0.same(*key),
                !(key is LOCATION) ==> crate::protocol::Http1::fields::last_line(self@, Name::Location)
                    == crate::protocol::Http1::fields::last_line(all, Name::Location),
            decreases self.0@.len() - i,
        {
            proof {
                assert(self.0@[i as int] == v0[k]);
                assert(v0.take(k + 1).drop_last() =~= v0.take(k) && v0.take(k + 1).last() == v0[k]);
                assert(v0.skip(k) =~= seq![v0[k]] + v0.skip(k + 1));
                k = k + 1;
            }
            if self.0[i].0.is(key) {
                let ghost v = self@;
                let ghost lines = self.0@;
                self.0.remove(i);
                proof {
                    assert forall|j: int| 0 <= j < self.0@.len() implies old(self).0@.contains(#[trigger] self.0@[j]) by {
                        assert(self.0@[j] == lines[if j < i { j } else { j + 1 }]);
                    }
                    if !(key is LOCATION) { last_line_remove(v, i as int, Name::Location); }
                    assert(self@ =~= v.remove(i as int));
                    assert(self.0@ =~= without(v0.take(k), *key) + v0.skip(k));
                }
            } else {
                i += 1;
                proof { assert(self.0@ =~= without(v0.take(k), *key) + v0.skip(k)); }
            }
        }
        proof { assert(v0.take(k) =~= v0); assert(self.0@ =~= without(v0, *key)); }
    }
}

/// The lines that do not have the name, in order.
pub open spec fn without(v: Seq<Line>, key: HeaderName) -> Seq<Line>
    decreases v.len(),
{
    if v.len() == 0 { Seq::empty() }
    else if v.last().0.same(key) { without(v.drop_last(), key) }
    else { without(v.drop_last(), key).push(v.last()) }
}

/// Taking the Connection lines out leaves the others.
proof fn others_kept(v: Seq<Line>)
    ensures other_lines(fields(without(v, HeaderName::CONNECTION)), Name::Connection) == other_lines(fields(v), Name::Connection),
    decreases v.len(),
{
    if v.len() > 0 {
        others_kept(v.drop_last());
        let w = without(v.drop_last(), HeaderName::CONNECTION);
        assert(fields(v).drop_last() =~= fields(v.drop_last()));
        assert(fields(w.push(v.last())).drop_last() =~= fields(w));
    } else {
        assert(fields(v) =~= Seq::empty());
        assert(fields(without(v, HeaderName::CONNECTION)) =~= Seq::empty());
    }
}

proof fn last_line_remove(v: Fields, i: int, n: Name)
    requires 0 <= i < v.len(), v[i].name != n,
    ensures crate::protocol::Http1::fields::last_line(v.remove(i), n) == crate::protocol::Http1::fields::last_line(v, n),
    decreases v.len(),
{
    let w = v.remove(i);
    if i == v.len() - 1 { assert(w =~= v.drop_last()); }
    else {
        assert(w.last() == v.last());
        assert(w.drop_last() =~= v.drop_last().remove(i));
        last_line_remove(v.drop_last(), i, n);
    }
}

/// `http::Uri`, taken apart. No contract: the claim does not speak of the target.
pub struct Uri {
    pub https: Option<bool>,
    pub authority: Option<Vec<u8>>,
    pub host: Option<Vec<u8>>,
    pub port: Option<u16>,
    /// `username()` and `password()` of the authority, when it has a userinfo.
    pub userinfo: Option<(Vec<u8>, Vec<u8>)>,
    pub path_and_query: Option<Vec<u8>>,
}

/// `Request<()>`.
pub struct Request {
    pub method: Method,
    pub uri: Uri,
    pub version: Version,
    pub headers: HeaderMap,
}

/// `Response<()>`.
pub struct Response {
    pub version: Version,
    pub status: StatusCode,
    pub headers: HeaderMap,
}

impl Uri {
    fn none() -> Uri { Uri { https: None, authority: None, host: None, port: None, userinfo: None, path_and_query: None } }
}

impl Request {
    /// `Request::new(())`
    pub fn empty() -> (r: Request) ensures r.headers.0@.len() == 0 {
        Request { method: Method::GET, uri: Uri::none(), version: Version::HTTP_11, headers: HeaderMap::new() }
    }
}

impl Response {
    pub open spec fn view(self) -> Head {
        Head { version: self.version@, status: self.status@, fields: self.headers@ }
    }
    pub fn status(&self) -> (r: StatusCode) ensures r == self.status { self.status }
    pub fn version(&self) -> (r: Version) ensures r == self.version { self.version }
    pub fn headers(&self) -> (r: &HeaderMap) ensures *r == self.headers { &self.headers }
}

} // verus!
