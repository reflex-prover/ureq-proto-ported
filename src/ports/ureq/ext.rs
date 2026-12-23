use vstd::prelude::*;
use crate::protocol::Http1::fields::{self, lower, split, trim, same_token, line_lists, lists, Name, Bytes};

use super::body::{chunked_bytes, trim_ows};
use super::error::Error;
use super::http::{fields as view_of, field, HeaderName, HeaderValue, Line, Method, StatusCode, Version, header};

verus! {

// [port, T5] The extension traits (`MethodExt`, `StatusExt`, `HeaderIterExt`) are inherent methods and functions.
impl Method {
    // [port, T7]
    pub fn is_http10(&self) -> bool {
        *self == Method::GET || *self == Method::HEAD || *self == Method::POST
    }

    // [port, T7]
    pub fn is_http11(&self) -> bool {
        *self == Method::PUT
            || *self == Method::DELETE
            || *self == Method::CONNECT
            || *self == Method::OPTIONS
            || *self == Method::TRACE
            || *self == Method::PATCH
            || *self == Method::QUERY
    }

    // [port, T7]
    pub fn need_request_body(&self) -> (r: bool)
        ensures r == super::client::prepare::needs_body(*self),
    {
        *self == Method::POST
            || *self == Method::PUT
            || *self == Method::PATCH
            || *self == Method::QUERY
    }

    // [port, T7]
    pub fn allow_request_body(&self) -> (r: bool)
        ensures r == super::client::sendreq::may_have_body(*self),
    {
        *self != Method::HEAD && *self != Method::CONNECT
    }

    // [port, T7]
    pub fn verify_version(&self, v: Version) -> Result<(), Error> {
        if v != Version::HTTP_10 && v != Version::HTTP_11 {
            return Err(Error::UnsupportedVersion);
        }

        let method_ok = self.is_http10() || v == Version::HTTP_11 && self.is_http11();

        if !method_ok {
            return Err(Error::MethodVersionMismatch);
        }

        Ok(())
    }
}

impl StatusCode {
    pub fn is_redirect_retaining_status(&self) -> (r: bool)
        ensures r == (self@ == 307 || self@ == 308),
    {
        *self == StatusCode::TEMPORARY_REDIRECT || *self == StatusCode::PERMANENT_REDIRECT
    }
}

/// `util::compare_lowercase_ascii`, over octets.
// [port, T9]
pub(crate) fn compare_lowercase_ascii(a: &[u8], lowercased: &[u8]) -> (r: bool)
    ensures r == same_token(a@, lowercased@),
{
    if a.len() != lowercased.len() {
        return false;
    }

    // [port, T3] `a.chars().zip(lowercased.chars())` as an index loop
    let mut i: usize = 0;
    while i < a.len()
        invariant i <= a@.len(), a@.len() == lowercased@.len(), forall|j: int| 0 <= j < i ==> lower(#[trigger] a@[j]) == lowercased@[j],
        decreases a@.len() - i,
    {
        let norm = if b'A' <= a[i] && a[i] <= b'Z' { a[i] + 32 } else { a[i] };
        proof { assert(norm == lower(a@[i as int])); }
        if norm != lowercased[i] {
            return false;
        }
        i += 1;
    }

    true
}

/// [port, T3] `value.split(',').any(|element| compare_lowercase_ascii(element.trim(), token))`.
fn line_has(value: &[u8], token: &[u8]) -> (r: bool)
    ensures r == line_lists(value@, token@),
{
    let mut start: usize = 0;
    let mut i: usize = 0;
    proof { assert(value@.take(0) =~= Seq::empty()); assert(value@.subrange(0, 0) =~= Seq::empty()); }
    while i < value.len()
        invariant
            start <= i <= value@.len(),
            split(value@.take(i as int)).len() > 0,
            split(value@.take(i as int)).last() == value@.subrange(start as int, i as int),
            forall|k: int| 0 <= k < split(value@.take(i as int)).len() - 1
                ==> !same_token(trim(#[trigger] split(value@.take(i as int))[k]), token@),
        decreases value@.len() - i,
    {
        let ghost before = split(value@.take(i as int));
        proof {
            let t = value@.take(i + 1);
            assert(t.drop_last() =~= value@.take(i as int));
            assert(t.last() == value@[i as int]);
        }
        if value[i] == b',' {
            if compare_lowercase_ascii(trim_ows(&value[start..i]), token) {
                proof {
                    split_prefix(value@, i as int, before.len() - 1);
                }
                return true;
            }
            start = i + 1;
            proof {
                assert(value@.subrange(i + 1, i + 1) =~= Seq::empty());
                assert forall|k: int| 0 <= k < split(value@.take(i + 1)).len() - 1
                    implies !same_token(trim(#[trigger] split(value@.take(i + 1))[k]), token@) by {
                    if k < before.len() - 1 { assert(split(value@.take(i + 1))[k] == before[k]); }
                }
            }
        } else {
            proof {
                assert(value@.subrange(start as int, i + 1) =~= value@.subrange(start as int, i as int).push(value@[i as int]));
                assert forall|k: int| 0 <= k < split(value@.take(i + 1)).len() - 1
                    implies !same_token(trim(#[trigger] split(value@.take(i + 1))[k]), token@) by {
                    assert(split(value@.take(i + 1))[k] == before[k]);
                }
            }
        }
        i += 1;
    }
    proof { assert(value@.take(i as int) =~= value@); }
    let r = compare_lowercase_ascii(trim_ows(&value[start..]), token);
    proof {
        assert(value@.subrange(start as int, i as int) =~= value@.skip(start as int));
        let s = split(value@);
        if r { assert(same_token(trim(s[s.len() - 1]), token@)); }
    }
    r
}

/// An element that a comma ends is an element of the whole line.
proof fn split_prefix(v: Bytes, i: int, k: int)
    requires 0 <= i < v.len(), v[i] == 0x2c, 0 <= k < split(v.take(i)).len(),
    ensures k < split(v).len(), split(v)[k] == split(v.take(i))[k],
    decreases v.len(),
{
    if i == v.len() - 1 {
        assert(v.take(i) =~= v.drop_last());
    } else {
        let w = v.drop_last();
        assert(w.take(i) =~= v.take(i));
        split_prefix(w, i, k);
        comma_splits(w, i);
    }
}

/// After a comma there is one more element than before it.
proof fn comma_splits(v: Bytes, i: int)
    requires 0 <= i < v.len(), v[i] == 0x2c,
    ensures split(v).len() > split(v.take(i)).len(), split(v.take(i)).len() > 0,
    decreases v.len(),
{
    fields::split_nonempty(v.take(i));
    if i == v.len() - 1 { assert(v.take(i) =~= v.drop_last()); }
    else { assert(v.drop_last().take(i) =~= v.take(i)); comma_splits(v.drop_last(), i); }
}

/// Whether any header line named `key` lists `token` as one of its
/// comma-separated elements.
///
/// Elements are trimmed of surrounding whitespace and compared ASCII
/// case-insensitively, as required for list-based fields such as
/// `Connection` (RFC 9110 §7.6.1) and `Expect` (RFC 9110 §10.1.1).
/// `token` must be given in lowercase.
// [port, T3] the iterator chain as a loop over the lines
// [fix F5: undisclosed] `value.to_str().ok()` is gone: every line named `key` counts
pub(crate) fn has(lines: &Vec<Line>, key: HeaderName, token: &[u8]) -> (r: bool)
    requires !(key is Other),
    ensures
        !(key@ is Other) ==> r == lists(view_of(lines@), key@, token@),
        r == exists|j: int| 0 <= j < lines@.len() && (#[trigger] lines@[j]).0.same(key) && line_lists(lines@[j].1@, token@),
{
    let mut i: usize = 0;
    while i < lines.len()
        invariant
            i <= lines@.len(), !(key is Other),
            !(key@ is Other) ==> forall|j: int| 0 <= j < i && (#[trigger] view_of(lines@)[j]).name == key@ ==> !line_lists(view_of(lines@)[j].value, token@),
            forall|j: int| 0 <= j < i && (#[trigger] lines@[j]).0.same(key) ==> !line_lists(lines@[j].1@, token@),
        decreases lines@.len() - i,
    {
        let ghost f = view_of(lines@)[i as int];
        proof { assert(f == field(lines@[i as int])); }
        if lines[i].0.is(&key) && line_has(lines[i].1.as_bytes(), token) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether there is a line named `key` (`HeaderMap::contains_key`).
// [port, T3] [port, T7] `HeaderMap::contains_key`
pub(crate) fn contains(lines: &Vec<Line>, key: HeaderName) -> (r: bool)
    requires !(key is Other),
    ensures !(key@ is Other) ==> r == fields::has(view_of(lines@), key@),
{
    let mut i: usize = 0;
    while i < lines.len()
        invariant
            i <= lines@.len(), !(key is Other),
            !(key@ is Other) ==> forall|j: int| 0 <= j < i ==> (#[trigger] view_of(lines@)[j]).name != key@,
        decreases lines@.len() - i,
    {
        proof { assert(view_of(lines@)[i as int] == field(lines@[i as int])); }
        if lines[i].0.is(&key) { return true; }
        i += 1;
    }
    false
}

/// [fix F1: undisclosed] The last non-empty element over all lines is `chunked`.
pub(crate) fn final_coding_is_chunked(lines: &Vec<Line>) -> (r: bool)
    ensures r == fields::final_chunked(view_of(lines@)),
{
    let mut i = lines.len();
    let ghost all = view_of(lines@);
    proof { assert(all.take(i as int) =~= all); }
    while i > 0
        invariant
            i <= lines@.len(), all == view_of(lines@),
            fields::last_element(all.take(i as int), Name::TransferEncoding) == fields::last_element(all, Name::TransferEncoding),
        decreases i,
    {
        i -= 1;
        proof {
            let t = all.take(i + 1);
            assert(t.drop_last() =~= all.take(i as int));
            assert(t.last() == field(lines@[i as int]));
        }
        if lines[i].0.is(&header::TRANSFER_ENCODING) {
            if let Some(e) = last_element(lines[i].1.as_bytes()) {
                return compare_lowercase_ascii(e, &chunked_bytes());
            }
        }
    }
    false
}

// [fix F1: undisclosed]
fn last_element(value: &[u8]) -> (r: Option<&[u8]>)
    ensures (match r { Some(e) => Some(e@), None => None }) == fields::last_of(split(value@)),
{
    let mut end = value.len();
    proof { assert(value@.take(end as int) =~= value@); }
    loop
        invariant
            end <= value@.len(),
            fields::last_of(split(value@.take(end as int))) == fields::last_of(split(value@)),
        decreases end,
    {
        let mut start = end;
        proof { assert(value@.subrange(end as int, end as int) =~= Seq::empty()); }
        while start > 0 && value[start - 1] != b','
            invariant
                start <= end <= value@.len(),
                forall|j: int| start <= j < end ==> #[trigger] value@[j] != 0x2c,
            decreases start,
        {
            start -= 1;
        }
        proof { last_piece(value@.take(end as int), start as int); }
        let e = trim_ows(&value[start..end]);
        proof {
            assert(value@.take(end as int).skip(start as int) =~= value@.subrange(start as int, end as int));
            assert(start > 0 ==> value@.take(end as int).take(start - 1) =~= value@.take(start - 1));
        }
        if e.len() > 0 { return Some(e); }
        if start == 0 {
            proof { reveal_with_fuel(fields::last_of, 2); }
            return None;
        }
        end = start - 1;
    }
}

/// The last element of a line starts after its last comma.
proof fn last_piece(v: Bytes, s: int)
    requires 0 <= s <= v.len(), s == 0 || v[s - 1] == 0x2c, forall|j: int| s <= j < v.len() ==> #[trigger] v[j] != 0x2c,
    ensures
        split(v).len() > 0, split(v).last() == v.skip(s),
        split(v).drop_last() == if s == 0 { Seq::<Bytes>::empty() } else { split(v.take(s - 1)) },
    decreases v.len(),
{
    if v.len() == 0 {
        assert(v.skip(s) =~= Seq::empty());
        assert(split(v).drop_last() =~= Seq::<Bytes>::empty());
    } else if s == v.len() {
        assert(v.skip(s) =~= Seq::empty());
        assert(v.take(s - 1) =~= v.drop_last());
        assert(split(v).drop_last() =~= split(v.drop_last()));
    } else {
        let w = v.drop_last();
        last_piece(w, s);
        assert(v.skip(s) =~= w.skip(s).push(v.last()));
        assert(split(v).drop_last() =~= split(w).drop_last());
        if s > 0 { assert(w.take(s - 1) =~= v.take(s - 1)); }
    }
}

} // verus!
