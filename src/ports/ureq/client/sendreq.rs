use vstd::prelude::*;
use crate::protocol::Http1::{initial, request_complete, Event, State};
use crate::protocol::Http1::fields;
use crate::protocol::Http1::framing::{complete, request_declares, Framing};

use crate::ports::ureq::body::BodyWriter;
use crate::ports::ureq::error::Error;
use crate::ports::ureq::http::{header, HeaderValue, Method, Uri, Version};
use crate::ports::ureq::util::Writer;

use super::amended::{self, added_coding, added_credentials, added_header, added_host, append, appended_none, appended_one, completes, completed, declares_nothing, decimal_text, default_port, fresh, other_header, AmendedRequest};
use super::state::{Await100, RecvResponse, SendBody, SendRequest};
use super::{BodyState, Call, Inner, RequestPhase, SendRequestResult};

verus! {

broadcast use crate::ports::ureq::coupling::lemma_grows_self;

/// Writing the head leaves what the caller set. Once, before the first octet, the client looks at the caller's lines: it
/// adds exactly the lines that are missing, and the body is the one the lines declare, or else the one the method calls
/// for. HEAD and CONNECT have a body only if the caller forces it.
pub open spec fn settled(a: Inner, z: Inner) -> bool {
    &&& z == (Inner { request: z.request, analyzed: z.analyzed, state: z.state, journal: z.journal, ..a })
    &&& z.state == (BodyState { phase: z.state.phase, writer: z.state.writer, ..a.state })
    &&& if a.analyzed || !z.analyzed {
        z.analyzed == a.analyzed && z.request == a.request && z.state.writer == a.state.writer
    } else {
        &&& completes(a.request, z.request, z.state.writer.mode is Chunked)
        &&& if declares_nothing(a.request@.fields) { z.state.writer == a.state.writer } else {
            exists|f: Framing| #[trigger] fresh(z.state.writer, f) && request_declares(a.request@, f)
        }
        &&& z.state.writer.body_left() ==> may_have_body(a.request.request.method) || a.force_send_body
    }
}

/// A HEAD or CONNECT request has no body of its own.
pub open spec fn may_have_body(m: Method) -> bool { !(m is HEAD) && !(m is CONNECT) }

impl Call<SendRequest> {
    /// Write the request to the buffer.
    pub fn write(&mut self, output: &mut [u8]) -> (r: Result<usize, Error>)
        requires old(self).inner.sending(),
        ensures
            self.inner.sending(), output@.len() == old(output)@.len(),
            r matches Ok(n) ==> n <= output@.len(),
            settled(old(self).inner, self.inner), r is Ok ==> self.inner.analyzed,
            self.inner.journal.kept(old(self).inner.journal) || self.inner.journal.did(old(self).inner.journal, Event::Request(self.inner.request@)),
    {
        self.maybe_analyze_request()?;

        let was_prelude = self.inner.state.phase.is_prelude();
        let mut w = Writer::new(output);
        let result = try_write_prelude(&self.inner.request, &mut self.inner.state, &mut w);

        // [port, T11] ghost: the head is out with this call
        if was_prelude && self.inner.state.phase.is_body() {
            self.inner.journal.tick(Ghost(Event::Request(self.inner.request@)));
        }
        result?;

        let output_used = w.len();

        Ok(output_used)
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

    // [port, T10] `headers_map` is not ported

    /// Check whether the entire request has been sent.
    pub fn can_proceed(&self) -> (r: bool)
        ensures r == (self.inner.state.phase is Body),
    {
        !self.inner.state.phase.is_prelude()
    }

    /// Attempt to proceed from this state to the next.
    pub fn proceed(mut self) -> (r: Result<Option<SendRequestResult>, Error>)
        requires self.inner.sending(),
        ensures
            r matches Ok(None) ==> !(self.inner.state.phase is Body),
            r is Err ==> !(self.inner.state.phase is Body),
            r matches Ok(Some(SendRequestResult::Await100(c))) ==> c.inner.awaiting() && c.inner == self.inner
                && self.inner.state.writer.body_left() && self.inner.await_100_continue,
            r matches Ok(Some(SendRequestResult::SendBody(c))) ==> c.inner.sending_body() && c.inner == self.inner
                && self.inner.state.writer.body_left() && !self.inner.await_100_continue,
            r matches Ok(Some(SendRequestResult::RecvResponse(c))) ==> c.inner.receiving() && c.inner.state.reader is None
                && c.inner.journal.did(self.inner.journal, Event::Sent) && c.inner == (Inner { journal: c.inner.journal, ..self.inner })
                && !self.inner.state.writer.body_left(),
    {
        if !self.can_proceed() {
            return Ok(None);
        }

        if self.inner.state.writer.has_body() {
            if self.inner.await_100_continue {
                Ok(Some(SendRequestResult::Await100(Call::wrap(self.inner))))
            } else {
                // TODO(martin): is this needed?
                self.maybe_analyze_request()?;
                let call = Call::wrap(self.inner);
                Ok(Some(SendRequestResult::SendBody(call)))
            }
        } else {
            proof { nothing_to_send(self.inner); }
            self.inner.journal.tick(Ghost(Event::Sent));
            let call = Call::wrap(self.inner);
            Ok(Some(SendRequestResult::RecvResponse(call)))
        }
    }

    // [port, T7] [port, T9]
    pub(crate) fn maybe_analyze_request(&mut self) -> (r: Result<(), Error>)
        requires old(self).inner.sending(),
        ensures
            self.inner.sending(), self.inner.journal.kept(old(self).inner.journal),
            self.inner.state.phase == old(self).inner.state.phase,
            r is Ok ==> self.inner.analyzed,
            settled(old(self).inner, self.inner), r is Err ==> self.inner == old(self).inner,
            old(self).inner.analyzed ==> r is Ok && self.inner == old(self).inner,
    {
        if self.inner.analyzed {
            return Ok(());
        }

        let info = self.inner.request.analyze(
            self.inner.state.writer,
            self.inner.state.allow_non_standard_methods,
        )?;

        let method = *self.inner.request.method();
        let send_body = (method.allow_request_body() || self.inner.force_send_body)
            && info.body_mode.has_body();

        if !send_body && info.body_mode.has_body() {
            return Err(Error::BodyNotAllowed);
        }

        let ghost first = self.inner.request;
        proof { appended_none(first); }
        if !info.req_host_header && method != Method::CONNECT {
            if self.inner.request.uri().host.is_some() {
                // User did not set a host header, and there is one in uri, we set that.
                // We need an owned value to set the host header.

                // This might append the port if it differs from the scheme default.
                let value = maybe_with_port(self.inner.request.uri());

                self.set_other(header::HOST, value, Ghost(info));
            }
        }

        let ghost mut named = self.inner.request;
        // [port, T3] the nested `if let` and `if` in the same order
        if self.inner.request.uri().authority.is_some() {
            if method != Method::CONNECT {
                if self.inner.request.uri().userinfo.is_some() && !info.req_auth_header {
                    let auth = basic_auth(self.inner.request.uri());
                    self.set_other(header::AUTHORIZATION, auth, Ghost(info));
                }
            } else if !info.req_host_header {
                let auth = HeaderValue::from_slice(self.inner.request.uri().authority.as_ref().unwrap().as_slice());
                self.set_other(header::HOST, auth, Ghost(info));
                proof { named = self.inner.request; }
            }
        } else if method == Method::CONNECT {
            // [fix F8]
            return Err(Error::BadHostHeader);
        }

        let ghost credited = self.inner.request;
        proof {
            appended_none(named);
            assert(amended::appended(first, named, added_host(first.request, first.lines())));
            assert(amended::appended(named, credited, added_credentials(first.request, first.lines())));
            appended_none(credited);
        }
        if !info.req_body_header && info.body_mode.has_body() {
            // User did not set a body header, we set one.
            let header = info.body_mode.body_header();
            let ghost before = self.inner.request;
            let ghost line = header;
            proof {
                assert(info.body_mode.mode is Chunked);
                crate::protocol::Http1::fields::split_nonempty(line.1@);
                chunked_line(line);
            }
            self.inner.request.set_header(header.0, header.1);
            proof {
                added_header(before, self.inner.request, line, info.body_mode);
                appended_one(before, self.inner.request, line);
            }
        }

        self.inner.state.writer = info.body_mode;

        self.inner.analyzed = true;
        proof {
            completed(first, named, credited, self.inner.request, info.body_mode.mode is Chunked);
            let i = self.inner;
            let f = if info.req_body_header {
                choose|f: Framing| #[trigger] fresh(info.body_mode, f) && request_declares(i.request@, f)
            } else if info.body_mode.mode is None { Framing::Empty } else { Framing::Chunked };
            assert(request_declares(i.request@, f) && i.state.writer.stands(f, Seq::empty(), 0));
            assert(i.s().out =~= Seq::empty());
        }
        Ok(())
    }

    /// `self.inner.request.set_header(name, value)?` for a name the rules do not read.
    // [port, T11]
    fn set_other(&mut self, name: crate::ports::ureq::http::HeaderName, value: HeaderValue, Ghost(info): Ghost<super::amended::RequestInfo>)
        requires old(self).inner.sending(), !old(self).inner.analyzed, name@ is Other, crate::ports::ureq::http::well_named(name), old(self).inner.request.settles(info),
        ensures
            self.inner.sending(), self.inner.request.settles(info), self.inner.request.request == old(self).inner.request.request,
            self.inner == (Inner { request: self.inner.request, ..old(self).inner }),
            amended::appended(old(self).inner.request, self.inner.request, seq![(name, value@)]),
    {
        let ghost before = self.inner.request;
        let ghost line = (name, value);
        self.inner.request.set_header(name, value);
        proof {
            other_header(before, self.inner.request, line);
            appended_one(before, self.inner.request, line);
            if info.req_body_header {
                let f = choose|f: Framing| #[trigger] fresh(info.body_mode, f) && request_declares(before@, f);
                assert(fresh(info.body_mode, f) && request_declares(self.inner.request@, f));
            }
        }
    }
}

proof fn chunked_line(l: crate::ports::ureq::http::Line)
    requires l.0@ is TransferEncoding, l.1@ == fields::chunked_token(),
    ensures super::amended::line_ok(l),
{
    super::amended::one_token(l.1@);
    reveal_with_fuel(fields::last_of, 2);
    assert(fields::split(l.1@).last() == l.1@);
}

/// A request with no body left to send is complete once its head is out.
proof fn nothing_to_send(i: Inner)
    requires i.sending(), i.state.phase is Body, !i.state.writer.body_left(),
    ensures request_complete(i.s()),
{
    let s = i.s();
    let f = choose|f: Framing| #[trigger] request_declares(i.request@, f) && i.state.writer.stands(f, s.out, s.direct);
    assert(request_declares(s.req.unwrap(), f));
}

// [port, T9] the text built octet by octet; [port, T10] `HeaderValue::from_str` cannot fail on a part of a `Uri`
// [port, T7]
fn maybe_with_port(uri: &Uri) -> (r: HeaderValue)
    requires uri.host is Some,
    ensures r@ == amended::host_text(*uri),
{
    let host = uri.host.as_ref().unwrap();
    let mut value = HeaderValue::from_slice(host.as_slice()).0;
    if let Some(port) = uri.port {
        let https = uri.https.unwrap_or(false);
        if port != default_port(https) {
            value.push(b':');
            append(&mut value, decimal_text(port).as_slice());
        }
    }
    HeaderValue(value)
}

/// `format!("Basic {}", BASE64_STANDARD.encode(format!("{}:{}", user, pass)))`
// [port, T9]
fn basic_auth(uri: &Uri) -> (r: HeaderValue)
    requires uri.userinfo is Some,
    ensures r@ == amended::basic_text(*uri),
{
    let creds = uri.userinfo.as_ref().unwrap();
    let mut plain = HeaderValue::from_slice(creds.0.as_slice()).0;
    plain.push(b':');
    append(&mut plain, creds.1.as_slice());
    let mut out = HeaderValue::from_slice(&[b'B', b'a', b's', b'i', b'c', b' ']).0;
    let mut i: usize = 0;
    let ghost head = out@;
    proof { assert(plain@.skip(0) =~= plain@); assert(head =~= seq![0x42u8, 0x61, 0x73, 0x69, 0x63, 0x20]); }
    while i < plain.len()
        invariant_except_break i <= plain@.len(), out@ + amended::base64(plain@.skip(i as int)) == head + amended::base64(plain@),
        ensures out@ == head + amended::base64(plain@),
        decreases plain@.len() - i,
    {
        let ghost (o, rest) = (out@, plain@.skip(i as int));
        let left = plain.len() - i;
        let a = plain[i];
        let b = if left > 1 { plain[i + 1] } else { 0 };
        let c = if left > 2 { plain[i + 2] } else { 0 };
        out.push(sextet(a / 4));
        out.push(sextet((a % 4) * 16 + b / 16));
        out.push(if left > 1 { sextet((b % 16) * 4 + c / 64) } else { b'=' });
        out.push(if left > 2 { sextet(c % 64) } else { b'=' });
        proof {
            let more = if rest.len() <= 3 { Seq::empty() } else { amended::base64(rest.skip(3)) };
            assert(rest[0] == a && (left > 1 ==> rest[1] == b) && (left > 2 ==> rest[2] == c));
            assert(out@ + more =~= o + amended::base64(rest));
            if left > 3 { assert(rest.skip(3) =~= plain@.skip(i + 3)); } else { assert(out@ + more =~= out@); }
        }
        if left <= 3 { break; }
        i += 3;
    }
    HeaderValue(out)
}

// [port, T9]
fn sextet(v: u8) -> (r: u8)
    requires v < 64,
    ensures r == amended::letter(v as int),
{
    if v < 26 { b'A' + v } else if v < 52 { b'a' + (v - 26) } else if v < 62 { b'0' + (v - 52) } else if v == 62 { b'+' } else { b'/' }
}

/// The prelude only moves the phase on.
spec fn moved(a: BodyState, b: BodyState) -> bool { b == (BodyState { phase: b.phase, ..a }) }

spec fn in_range(p: RequestPhase, r: AmendedRequest) -> bool { p matches RequestPhase::Headers(i) ==> i <= r.lines().len() }

#[verifier::deprecated_postcondition_mut_ref_style(false)]
fn try_write_prelude(
    request: &AmendedRequest,
    state: &mut BodyState,
    w: &mut Writer,
) -> (r: Result<(), Error>)
    requires
        old(w).wf(), in_range(old(state).phase, *request),
        request.request.method == Method::CONNECT ==> request.request.uri.authority is Some,
    ensures
        final(w).wf(), final(w).out@.len() == old(w).out@.len(), final(final(w).out)@ == final(old(w).out)@,
        moved(*old(state), *final(state)), in_range(final(state).phase, *request),
        old(state).phase is Body ==> final(state).phase is Body,
{
    let at_start = w.len();

    loop
        invariant
            w.wf(), at_start <= w.pos, w.out@.len() == old(w).out@.len(), final(w.out)@ == final(old(w).out)@,
            moved(*old(state), *state), in_range(state.phase, *request),
            old(state).phase is Body ==> state.phase is Body,
            request.request.method == Method::CONNECT ==> request.request.uri.authority is Some,
        decreases (if state.phase is Line { 1int } else { 0 }),
    {
        if try_write_prelude_part(request, state, w) {
            continue;
        }

        let written = w.len() - at_start;

        if written > 0 || state.phase.is_body() {
            return Ok(());
        } else {
            return Err(Error::OutputOverflow);
        }
    }
}

// [port, T3] [port, T6]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
fn try_write_prelude_part(request: &AmendedRequest, state: &mut BodyState, w: &mut Writer) -> (r: bool)
    requires
        old(w).wf(), in_range(old(state).phase, *request),
        request.request.method == Method::CONNECT ==> request.request.uri.authority is Some,
    ensures
        final(w).wf(), final(w).pos >= old(w).pos, final(w).out@.len() == old(w).out@.len(), final(final(w).out)@ == final(old(w).out)@,
        moved(*old(state), *final(state)), in_range(final(state).phase, *request),
        old(state).phase is Body ==> final(state).phase is Body,
        r ==> old(state).phase is Line && !(final(state).phase is Line),
{
    match state.phase {
        RequestPhase::Line => {
            let success = w.put(request.prelude(state.absolute_form).as_slice());
            if success {
                state.phase = RequestPhase::Headers(0);
            }
            success
        }

        RequestPhase::Headers(at) => {
            let mut index = at;
            let header_count = request.headers_len();

            if header_count > 0 {
                do_write_headers(request, &mut index, header_count, w);
            }

            // [port, T2] `index` is a copy, put back here
            state.phase = RequestPhase::Headers(index);
            if index == header_count {
                state.phase = RequestPhase::Body;
            }
            false
        }

        // We're past the header.
        _ => false,
    }
}

// [port, T3] `headers.skip(*index)` as an index loop; [port, T6] the closure of `try_write` as one buffer, written
// whole or not at all
// [port, T9]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
fn do_write_headers(request: &AmendedRequest, index: &mut usize, header_count: usize, w: &mut Writer)
    requires old(w).wf(), 0 < header_count <= request.lines().len(), *old(index) <= request.lines().len(),
    ensures
        final(w).wf(), final(w).pos >= old(w).pos, final(w).out@.len() == old(w).out@.len(), final(final(w).out)@ == final(old(w).out)@,
        *final(index) <= request.lines().len(),
{
    let last_index = header_count - 1;
    while *index < header_count
        invariant
            w.wf(), w.pos >= old(w).pos, w.out@.len() == old(w).out@.len(), final(w.out)@ == final(old(w).out)@,
            *index <= request.lines().len(), header_count <= request.lines().len(), last_index == header_count - 1,
        decreases header_count - *index,
    {
        let h = request.line(*index);
        let mut text = h.0.text().0;
        append(&mut text, &[b':', b' ']);
        append(&mut text, h.1.as_bytes());
        append(&mut text, &[b'\r', b'\n']);
        if *index == last_index {
            append(&mut text, &[b'\r', b'\n']);
        }
        let success = w.put(text.as_slice());

        if success {
            *index += 1;
        } else {
            break;
        }
    }
}

} // verus!
