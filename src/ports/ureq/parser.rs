use vstd::prelude::*;
use crate::protocol::Http1::Grammar;
use crate::protocol::Http1::fields::{Bytes, Field};
use crate::protocol::Http1::framing::{self, Head};

use super::error::Error;
use super::http::{field, name_of, HeaderMap, HeaderName, HeaderValue, Line, Response, StatusCode, Version};

verus! {

// ---- the host: httparse ----

/// What `httparse::Response` holds after `parse`: the header slots, the unused ones with an empty name.
pub struct Parsed {
    pub version: Option<u8>,
    pub code: Option<u16>,
    pub headers: Vec<(Vec<u8>, Vec<u8>)>,
}

pub enum Status {
    Complete(usize, Parsed),
    Partial(Parsed),
}

/// A head as httparse reads it: the minor version, the three-digit code and the field lines.
pub struct RawHead {
    pub version: nat,
    pub code: nat,
    pub lines: Seq<(Bytes, Bytes)>,
}

pub open spec fn raw_lines(v: Seq<(Vec<u8>, Vec<u8>)>) -> Seq<(Bytes, Bytes)> {
    v.map_values(|l: (Vec<u8>, Vec<u8>)| (l.0@, l.1@))
}

/// The slots before the first with an empty name.
pub open spec fn named(v: Seq<(Bytes, Bytes)>) -> Seq<(Bytes, Bytes)>
    decreases v.len(),
{
    if v.len() == 0 || v[0].0.len() == 0 { Seq::empty() } else { seq![v[0]] + named(v.drop_first()) }
}

impl Parsed {
    pub open spec fn view(self) -> RawHead {
        RawHead { version: self.version.unwrap() as nat, code: self.code.unwrap() as nat, lines: named(raw_lines(self.headers@)) }
    }
}

/// [port, T6] `httparse` 1.x, called through this contract (docs/ghost-log/ureq/host-contract.md). The two
/// functions say what the parser makes of an octet string; nothing is assumed of them.
pub trait HeadParser {
    /// `b` is exactly one complete response head, and this is what it says.
    spec fn head(&self, b: Bytes) -> Option<RawHead>;

    /// `b` is the start of a head with at least a complete status code, and this is what it says so far.
    spec fn partial(&self, b: Bytes) -> Option<RawHead>;

    /// `httparse::Response::new(&mut [EMPTY_HEADER; max_headers]).parse(input)`.
    // [port, T6]
    fn parse(&self, input: &[u8], max_headers: usize) -> (r: Result<Status, Error>)
        ensures
            r matches Ok(Status::Complete(n, p)) ==> {
                &&& 0 < n <= input@.len()
                &&& p.version is Some && p.code is Some
                &&& self.head(input@.take(n as int)) == Some(p@)
            },
            r matches Ok(Status::Partial(p)) ==> {
                &&& forall|n: int| 0 <= n <= input@.len() ==> self.head(#[trigger] input@.take(n)) is None
                &&& p.version is Some && p.code is Some ==> input@.len() > 0 && self.partial(input@) == Some(p@)
            },
    ;
}

/// What a head says to the protocol. Codes under 100 and versions other than 1.0 and 1.1 are no response.
pub open spec fn lift(r: Option<RawHead>) -> Option<Head> {
    match r {
        Some(h) => if h.version <= 1 && 100 <= h.code <= 999 {
            Some(Head {
                version: if h.version == 0 { framing::Version::V10 } else { framing::Version::V11 },
                status: h.code,
                fields: h.lines.map_values(|l: (Bytes, Bytes)| Field { name: name_of(l.0), value: l.1 }),
            })
        } else { None },
        None => None,
    }
}

pub open spec fn grammar<H: HeadParser>(host: &H) -> Grammar {
    Grammar { head: |b: Bytes| lift(host.head(b)), partial: |b: Bytes| lift(host.partial(b)) }
}

/// No complete head has arrived.
pub open spec fn no_head<H: HeadParser>(host: &H, b: Bytes) -> bool {
    forall|n: int| 0 <= n <= b.len() ==> host.head(#[trigger] b.take(n)) is None
}

// ---- parser.rs ----

// [port, T3] [port, T6] [port, T7] [port, T8]
pub fn try_parse_response<H: HeadParser>(host: &H, input: &[u8], max_headers: usize) -> (r: Result<Option<(usize, Response)>, Error>)
    ensures
        r matches Ok(Some(p)) ==> 0 < p.0 <= input@.len() && (grammar(host).head)(input@.take(p.0 as int)) == Some(p.1@),
        r matches Ok(None) ==> no_head(host, input@),
{
    let maybe_input_used = match host.parse(input, max_headers) {
        Ok(v) => v,
        Err(e) => {
            return Err(e);
        }
    };

    let Status::Complete(input_used, res) = maybe_input_used else {
        return Ok(None);
    };

    let version = {
        // unwrap: Looking at the impl of parse(), version cannot be None.
        let v = res.version.unwrap_or(1);
        match v {
            0 => Version::HTTP_10,
            1 => Version::HTTP_11,
            _ => return Err(Error::UnsupportedVersion),
        }
    };

    let status = {
        // unwrap: Looking at the impl of parse(), code cannot be None.
        let v = res.code.unwrap_or(000);
        status_code(v)?
    };

    let headers = build_headers(&res.headers)?;

    let response = Response { version, status, headers };

    Ok(Some((input_used, response)))
}

// [port, T7] [port, T8]
fn status_code(v: u16) -> (r: Result<StatusCode, Error>)
    ensures r matches Ok(s) ==> s.0 == v && 100 <= v <= 999,
{
    if 100 <= v && v <= 999 { Ok(StatusCode(v)) } else { Err(Error::HttpParseFail) }
}

/// [port, T3] The two loops `for h in res.headers { builder = builder.header(..) }`: the one of the partial parse stops
/// at the first empty name; after a complete parse there is none (httparse shrinks the slice to the lines it read).
fn build_headers(slots: &Vec<(Vec<u8>, Vec<u8>)>) -> (r: Result<HeaderMap, Error>)
    ensures r matches Ok(m) ==> m@ == named(raw_lines(slots@)).map_values(|l: (Bytes, Bytes)| Field { name: name_of(l.0), value: l.1 }),
{
    let ghost all = raw_lines(slots@);
    let ghost to = |l: (Bytes, Bytes)| Field { name: name_of(l.0), value: l.1 };
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof { assert(all.take(0) + named(all.skip(0)) =~= named(all)) by { assert(all.skip(0) =~= all); } }
    while i < slots.len()
        invariant
            i <= slots@.len(), all == raw_lines(slots@), to == (|l: (Bytes, Bytes)| Field { name: name_of(l.0), value: l.1 }),
            named(all) == all.take(i as int) + named(all.skip(i as int)),
            HeaderMap(out)@ =~= all.take(i as int).map_values(to),
        decreases slots@.len() - i,
    {
        proof { assert(all[i as int] == (slots@[i as int].0@, slots@[i as int].1@)); assert(all.skip(i as int)[0] == all[i as int]); }
        // On a partial parse, httparse leaves the unparsed slots as
        // EMPTY_HEADER. A parsed header always has a non-empty name, since
        // the first byte of a header line must be a token character. The
        // value however can legitimately be empty, so only the name tells
        // us where the parsed headers end.
        if slots[i].0.len() == 0 {
            proof { assert(named(all) =~= all.take(i as int)); }
            return Ok(HeaderMap(out));
        }
        let name = match HeaderName::from_bytes(slots[i].0.as_slice()) {
            Some(name) => name,
            None => return Err(Error::HttpParseFail),
        };
        let line = (name, HeaderValue::from_slice(slots[i].1.as_slice()));
        proof {
            assert(all.skip(i as int).drop_first() =~= all.skip(i + 1));
            assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
            assert(all.take(i + 1) + named(all.skip(i + 1)) =~= all.take(i as int) + (seq![all[i as int]] + named(all.skip(i + 1))));
            assert(field(line) == to(all[i as int]));
        }
        let ghost before = out@;
        out.push(line);
        proof { assert(HeaderMap(out)@ =~= super::http::fields(before).push(field(line))); }
        i += 1;
    }
    proof { assert(all.skip(i as int) =~= Seq::empty()); assert(named(all) =~= all.take(i as int)); }
    Ok(HeaderMap(out))
}

// [port, T3] [port, T6] [port, T7] [port, T8]
pub fn try_parse_partial_response<H: HeadParser>(host: &H, input: &[u8], max_headers: usize) -> (r: Result<Option<Response>, Error>)
    ensures
        no_head(host, input@) ==> (r matches Ok(Some(p)) ==> input@.len() > 0 && (grammar(host).partial)(input@) == Some(p@)),
{
    let res = match host.parse(input, max_headers) {
        Ok(Status::Complete(n, p)) => {
            proof { assert(host.head(input@.take(n as int)) == Some(p@)); }
            p
        }
        Ok(Status::Partial(p)) => p,
        Err(e) => {
            return Err(e);
        }
    };

    let version = {
        match res.version {
            Some(0) => Version::HTTP_10,
            Some(1) => Version::HTTP_11,
            _ => return Ok(None),
        }
    };

    let status = {
        let v = match res.code {
            Some(v) => v,
            None => return Ok(None),
        };
        status_code(v)?
    };

    let headers = build_headers(&res.headers)?;

    let response = Response { version, status, headers };

    Ok(Some(response))
}

} // verus!
