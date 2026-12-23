//! Header fields and their list syntax: RFC 9110 section 5.3 (repeated lines form one list), section 5.6.1
//! (`#element`: comma separated, optional whitespace around, empty elements ignored) and section 8.6
//! (Content-Length). Values are the octets received.
use vstd::prelude::*;

verus! {

pub type Bytes = Seq<u8>;

/// The field names the framing and connection rules read. Every other name is `Other`.
pub enum Name {
    ContentLength,
    TransferEncoding,
    Connection,
    Location,
    Other,
}

pub struct Field {
    pub name: Name,
    pub value: Bytes,
}

pub type Fields = Seq<Field>;

// ---- octets ----

pub open spec fn is_ows(b: u8) -> bool { b == 0x20 || b == 0x09 }

pub open spec fn lower(b: u8) -> u8 {
    if 0x41 <= b <= 0x5a { (b + 0x20) as u8 } else { b }
}

/// Equal up to ASCII case (transfer-coding names, connection options). `t` is given in lower case.
pub open spec fn same_token(v: Bytes, t: Bytes) -> bool {
    v.len() == t.len() && forall|i: int| 0 <= i < v.len() ==> lower(#[trigger] v[i]) == t[i]
}

pub open spec fn trim_start(v: Bytes) -> Bytes
    decreases v.len(),
{
    if v.len() > 0 && is_ows(v[0]) { trim_start(v.drop_first()) } else { v }
}

pub open spec fn trim_end(v: Bytes) -> Bytes
    decreases v.len(),
{
    if v.len() > 0 && is_ows(v.last()) { trim_end(v.drop_last()) } else { v }
}

pub open spec fn trim(v: Bytes) -> Bytes { trim_end(trim_start(v)) }

// "chunked", "close", "keep-alive"
pub open spec fn chunked_token() -> Bytes { seq![0x63u8, 0x68, 0x75, 0x6e, 0x6b, 0x65, 0x64] }
pub open spec fn close_token() -> Bytes { seq![0x63u8, 0x6c, 0x6f, 0x73, 0x65] }
pub open spec fn keep_alive_token() -> Bytes {
    seq![0x6bu8, 0x65, 0x65, 0x70, 0x2d, 0x61, 0x6c, 0x69, 0x76, 0x65]
}

// ---- lists ----

/// The elements of one line: its value split at every comma, untrimmed.
pub open spec fn split(v: Bytes) -> Seq<Bytes>
    decreases v.len(),
{
    if v.len() == 0 { seq![Seq::empty()] }
    else if v.last() == 0x2c { split(v.drop_last()).push(Seq::empty()) }
    else {
        let p = split(v.drop_last());
        p.drop_last().push(p.last().push(v.last()))
    }
}

pub open spec fn has(fs: Fields, n: Name) -> bool {
    exists|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).name == n
}

/// Some element of the line is the token.
pub open spec fn line_lists(v: Bytes, t: Bytes) -> bool {
    exists|i: int| 0 <= i < split(v).len() && same_token(trim(#[trigger] split(v)[i]), t)
}

/// Some line named `n` lists the token.
pub open spec fn lists(fs: Fields, n: Name, t: Bytes) -> bool {
    exists|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).name == n && line_lists(fs[i].value, t)
}

/// The last non-empty element of a sequence of elements.
pub open spec fn last_of(es: Seq<Bytes>) -> Option<Bytes>
    decreases es.len(),
{
    if es.len() == 0 { None }
    else if trim(es.last()).len() > 0 { Some(trim(es.last())) }
    else { last_of(es.drop_last()) }
}

/// The last non-empty element over all lines named `n`: the final transfer coding when `n` is
/// Transfer-Encoding.
pub open spec fn last_element(fs: Fields, n: Name) -> Option<Bytes>
    decreases fs.len(),
{
    if fs.len() == 0 { None }
    else if fs.last().name == n && last_of(split(fs.last().value)) is Some { last_of(split(fs.last().value)) }
    else { last_element(fs.drop_last(), n) }
}

/// The last line named `n`.
pub open spec fn last_line(fs: Fields, n: Name) -> Option<Bytes>
    decreases fs.len(),
{
    if fs.len() == 0 { None }
    else if fs.last().name == n { Some(fs.last().value) }
    else { last_line(fs.drop_last(), n) }
}

/// The lines not named `n`, in order.
pub open spec fn other_lines(fs: Fields, n: Name) -> Fields
    decreases fs.len(),
{
    if fs.len() == 0 { Seq::empty() }
    else if fs.last().name == n { other_lines(fs.drop_last(), n) }
    else { other_lines(fs.drop_last(), n).push(fs.last()) }
}

pub open spec fn final_chunked(fs: Fields) -> bool {
    last_element(fs, Name::TransferEncoding) matches Some(e) && same_token(e, chunked_token())
}

// ---- Content-Length ----

pub open spec fn is_digit(b: u8) -> bool { 0x30 <= b <= 0x39 }

pub open spec fn decimal(v: Bytes) -> nat
    decreases v.len(),
{
    if v.len() == 0 { 0 } else { decimal(v.drop_last()) * 10 + (v.last() - 0x30) as nat }
}

pub open spec fn all_digits(v: Bytes) -> bool {
    v.len() > 0 && forall|i: int| 0 <= i < v.len() ==> is_digit(#[trigger] v[i])
}

/// `1*DIGIT` with optional whitespace around it.
pub open spec fn number(v: Bytes) -> Option<nat> {
    if all_digits(trim(v)) { Some(decimal(trim(v))) } else { None }
}

/// Every element of the line is the number `n`.
pub open spec fn line_is(v: Bytes, n: nat) -> bool {
    forall|i: int| 0 <= i < split(v).len() ==> number(#[trigger] split(v)[i]) == Some(n)
}

/// RFC 9112 section 6.3 item 5: a valid Content-Length is one number, or a list whose values are all
/// valid and all the same.
pub open spec fn length_is(fs: Fields, n: nat) -> bool {
    &&& has(fs, Name::ContentLength)
    &&& forall|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).name == Name::ContentLength ==> line_is(fs[i].value, n)
}

pub proof fn split_nonempty(v: Bytes)
    ensures split(v).len() > 0,
    decreases v.len(),
{
    if v.len() > 0 { split_nonempty(v.drop_last()); }
}

/// The length a set of fields declares is unique.
pub proof fn length_unique(fs: Fields, a: nat, b: nat)
    requires length_is(fs, a), length_is(fs, b),
    ensures a == b,
{
    let i = choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).name == Name::ContentLength;
    split_nonempty(fs[i].value);
    let e = split(fs[i].value)[0];
    assert(number(e) == Some(a));
    assert(number(e) == Some(b));
}

} // verus!
