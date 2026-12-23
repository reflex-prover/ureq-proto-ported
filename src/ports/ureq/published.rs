//! The contract of each public function of the client, stated a second time. Like `theorem_exec_ureq`, this file is what
//! is claimed: each function here calls one of the client's, asks no more than is written here, and promises what is
//! written here. So a contract cannot be weakened, or its precondition strengthened, in the client alone. The lemma at
//! the end does the same for the definitions the contracts are written with.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::*;
use crate::protocol::ghost_log_io::*;
use crate::protocol::ghost_log_local::wf;
use crate::protocol::Http1::{*, chunked::{self, chunks_bytes, content, decode, Chunk, Pos}, fields::{self, Bytes, Name}, framing::{self, complete, content_of, redirection, request_declares, Framing, Head}};
use super::body::{chunks_fit, in_chunks, last_chunk, strict, writes_on, BodyMode, BodyReader, BodyWriter, SenderMode};
use super::chunk::Dechunker;
use super::client::{*, state::*};
use super::client::amended::{added, base64, basic_text, completes, declares_nothing, digits, fresh, has_line, host_text, letter, line_ok, lines_ok, plain, AmendedRequest};
use super::client::prepare::{asks_continue, continue_token, needs_body};
use super::client::sendreq::{may_have_body, settled};
use super::client::recvbody::body_step;
use super::client::recvresp::{only_answered, response_step};
use super::client::redirect::{carried, follows, no_body, trusts};
use super::close_reason::CloseReason;
use super::coupling::{gained, rx, tx, Journal};
use super::error::Error;
use super::http::{header, reserved, well_named, without, HeaderMap, HeaderName, HeaderValue, Line, Method, Request, Response, StatusCode, Uri, Version};
use super::parser::{grammar, HeadParser, Parsed, RawHead, Status};

verus! {

fn prepare_new(request: Request, Ghost(g): Ghost<Grammar>) -> (r: Result<Call<Prepare>, Error>)
    requires lines_ok(request.headers.0@),
    ensures r matches Ok(c) && c.inner.prepared() && c.inner.journal.grammar() == g
        && c.inner.request.request == request && c.inner.request.headers@.len() == 0
        && c.inner.journal.received@@.len() == 0 && c.inner.journal.sent@@.len() == 0
        && c.inner.await_100_continue == asks_continue(request.headers.0@)
        && (if needs_body(request.method) { c.inner.state.writer.mode is Chunked } else { c.inner.state.writer.mode is None }),
{
    Call::<Prepare>::new(request, Ghost(g))
}

fn prepare_method(me: &Call<Prepare>) -> (r: &Method)
    ensures *r == me.inner.request.request.method,
{
    me.method()
}

fn prepare_uri(me: &Call<Prepare>) -> (r: &Uri)
    ensures *r == me.inner.request.request.uri,
{
    me.uri()
}

fn prepare_version(me: &Call<Prepare>) -> (r: Version)
    ensures r == me.inner.request.request.version,
{
    me.version()
}

fn prepare_headers(me: &Call<Prepare>) -> (r: &HeaderMap)
    ensures *r == me.inner.request.request.headers,
{
    me.headers()
}

fn prepare_allow_non_standard_methods(me: &mut Call<Prepare>, v: bool)
    requires old(me).inner.prepared(),
    ensures me.inner.prepared(), me.inner.journal.kept(old(me).inner.journal), me.inner == (Inner { state: BodyState { allow_non_standard_methods: v, ..old(me).inner.state }, ..old(me).inner }),
{
    me.allow_non_standard_methods(v)
}

fn prepare_absolute_form(me: &mut Call<Prepare>, v: bool)
    requires old(me).inner.prepared(),
    ensures me.inner.prepared(), me.inner.journal.kept(old(me).inner.journal), me.inner == (Inner { state: BodyState { absolute_form: v, ..old(me).inner.state }, ..old(me).inner }),
{
    me.absolute_form(v)
}

fn prepare_header(me: &mut Call<Prepare>, key: HeaderName, value: HeaderValue) -> (r: Result<(), Error>)
    requires old(me).inner.prepared(), line_ok((key, value)),
    ensures
        r is Ok, me.inner.prepared(), me.inner.journal.kept(old(me).inner.journal),
        me.inner.request.request == old(me).inner.request.request,
        me.inner.request.headers@ == old(me).inner.request.headers@.push((key, value)),
        me.inner == (Inner { request: me.inner.request, close_reason: me.inner.close_reason, ..old(me).inner }),
{
    me.header(key, value)
}

fn prepare_force_send_body(me: &mut Call<Prepare>)
    requires old(me).inner.prepared(),
    ensures me.inner.prepared(), me.inner.journal.kept(old(me).inner.journal), me.inner == (Inner { force_send_body: true, ..old(me).inner }),
{
    me.force_send_body()
}

fn prepare_proceed(me: Call<Prepare>) -> (r: Call<SendRequest>)
    requires me.inner.prepared(),
    ensures r.inner.sending(), r.inner == me.inner,
{
    me.proceed()
}

fn send_request_write(me: &mut Call<SendRequest>, output: &mut [u8]) -> (r: Result<usize, Error>)
    requires old(me).inner.sending(),
    ensures
        me.inner.sending(), output@.len() == old(output)@.len(),
        r matches Ok(n) ==> n <= output@.len(),
        settled(old(me).inner, me.inner), r is Ok ==> me.inner.analyzed,
        me.inner.journal.kept(old(me).inner.journal) || me.inner.journal.did(old(me).inner.journal, Event::Request(me.inner.request@)),
{
    me.write(output)
}

fn send_request_method(me: &Call<SendRequest>) -> (r: &Method)
    ensures *r == me.inner.request.request.method,
{
    me.method()
}

fn send_request_uri(me: &Call<SendRequest>) -> (r: &Uri)
    ensures *r == me.inner.request.request.uri,
{
    me.uri()
}

fn send_request_version(me: &Call<SendRequest>) -> (r: Version)
    ensures r == me.inner.request.request.version,
{
    me.version()
}

fn send_request_can_proceed(me: &Call<SendRequest>) -> (r: bool)
    ensures r == (me.inner.state.phase is Body),
{
    me.can_proceed()
}

fn send_request_proceed(me: Call<SendRequest>) -> (r: Result<Option<SendRequestResult>, Error>)
    requires me.inner.sending(),
    ensures
        r matches Ok(None) ==> !(me.inner.state.phase is Body),
        r is Err ==> !(me.inner.state.phase is Body),
        r matches Ok(Some(SendRequestResult::Await100(c))) ==> c.inner.awaiting() && c.inner == me.inner
            && me.inner.state.writer.body_left() && me.inner.await_100_continue,
        r matches Ok(Some(SendRequestResult::SendBody(c))) ==> c.inner.sending_body() && c.inner == me.inner
            && me.inner.state.writer.body_left() && !me.inner.await_100_continue,
        r matches Ok(Some(SendRequestResult::RecvResponse(c))) ==> c.inner.receiving() && c.inner.state.reader is None
            && c.inner.journal.did(me.inner.journal, Event::Sent) && c.inner == (Inner { journal: c.inner.journal, ..me.inner })
            && !me.inner.state.writer.body_left(),
{
    me.proceed()
}

fn await_100_try_read_100<H: HeadParser>(me: &mut Call<Await100>, host: &H, input: &[u8]) -> (r: Result<usize, Error>)
    requires
        old(me).inner.awaiting(), old(me).inner.await_100_continue,
        old(me).inner.journal.grammar() == grammar(host),
    ensures
        me.inner.awaiting(), me.inner.journal.grammar() == grammar(host),
        me.inner == (Inner {
            await_100_continue: me.inner.await_100_continue, close_reason: me.inner.close_reason, journal: me.inner.journal,
            state: BodyState { writer: me.inner.state.writer, ..old(me).inner.state }, ..old(me).inner
        }),
        // only a refusal gives up the body and the connection
        !(r matches Ok(n) && n == 0 && !me.inner.await_100_continue) ==>
            me.inner == (Inner { await_100_continue: me.inner.await_100_continue, journal: me.inner.journal, ..old(me).inner }),
        r matches Ok(n) ==> n <= input@.len() && if n > 0 {
            exists|h: Head| #[trigger] me.inner.journal.did(old(me).inner.journal, Event::Interim(input@.take(n as int), h))
                && me.inner.await_100_continue == (h.status != 100)
        } else {
            me.inner.journal.kept(old(me).inner.journal) && me.inner.await_100_continue || me.inner.journal.refused(old(me).inner.journal, input@) && !me.inner.await_100_continue
                && me.inner.closes() && me.inner.state.writer.mode is None
        },
        r is Err ==> me.inner.journal.kept(old(me).inner.journal) && !me.inner.await_100_continue,
{
    me.try_read_100(host, input)
}

fn await_100_can_keep_await_100(me: &Call<Await100>) -> (r: bool)
    ensures r == me.inner.await_100_continue,
{
    me.can_keep_await_100()
}

fn await_100_proceed(me: Call<Await100>) -> (r: Result<Await100Result, Error>)
    requires me.inner.awaiting(),
    ensures
        r is Ok,
        r matches Ok(Await100Result::SendBody(c)) ==> me.inner.s().refusal is None && c.inner.sending_body() && c.inner == me.inner,
        r matches Ok(Await100Result::RecvResponse(c)) ==> me.inner.s().refusal is Some && c.inner.receiving() && c.inner.state.reader is None && c.inner == me.inner,
{
    me.proceed()
}

fn send_body_write(me: &mut Call<SendBody>, input: &[u8], output: &mut [u8]) -> (r: Result<(usize, usize), Error>)
    requires old(me).inner.sending_body(),
    ensures
        me.inner.sending_body(), output@.len() == old(output)@.len(),
        me.inner == (Inner { state: BodyState { writer: me.inner.state.writer, ..old(me).inner.state }, journal: me.inner.journal, ..old(me).inner }),
        r matches Ok(n) ==> n.0 <= input@.len() && n.1 <= output@.len()
            && writes_on(old(me).inner.state.writer, me.inner.state.writer, input@, n.0 as int, output@.take(n.1 as int))
            && me.inner.journal.did(old(me).inner.journal, Event::Write(output@.take(n.1 as int))),
        r is Err ==> me.inner == old(me).inner && me.inner.journal.kept(old(me).inner.journal),
{
    me.write(input, output)
}

fn send_body_consume_direct_write(me: &mut Call<SendBody>, amount: usize) -> (r: Result<(), Error>)
    requires old(me).inner.sending_body(),
    ensures
        me.inner.sending_body(),
        me.inner == (Inner { state: BodyState { writer: me.inner.state.writer, ..old(me).inner.state }, journal: me.inner.journal, ..old(me).inner }),
        r is Ok ==> (old(me).inner.state.writer.mode matches SenderMode::Sized(left) && amount <= left
            && me.inner.state.writer == (BodyWriter { mode: SenderMode::Sized((left - amount) as u64), ended: old(me).inner.state.writer.ended || amount == left })),
        r is Ok ==> me.inner.journal.did(old(me).inner.journal, Event::Direct(amount as nat)),
        r is Err ==> me.inner == old(me).inner && me.inner.journal.kept(old(me).inner.journal),
{
    me.consume_direct_write(amount)
}

fn send_body_calculate_max_input(me: &Call<SendBody>, output_len: usize) -> (r: usize)
    ensures if me.inner.state.writer.mode is Chunked { chunks_fit(r as nat, output_len as nat) && !chunks_fit(r as nat + 1, output_len as nat) } else { r == output_len },
{
    me.calculate_max_input(output_len)
}

fn send_body_is_chunked(me: &Call<SendBody>) -> (r: bool)
    ensures r == (me.inner.state.writer.mode is Chunked),
{
    me.is_chunked()
}

fn send_body_can_proceed(me: &Call<SendBody>) -> (r: bool)
    ensures r == me.inner.state.writer.ended,
{
    me.can_proceed()
}

fn send_body_proceed(me: Call<SendBody>) -> (r: Option<Call<RecvResponse>>)
    requires me.inner.sending_body(),
    ensures
        r is None ==> !me.inner.state.writer.ended,
        r matches Some(c) ==> c.inner.receiving() && c.inner.state.reader is None && c.inner.journal.did(me.inner.journal, Event::Sent)
            && c.inner == (Inner { journal: c.inner.journal, ..me.inner }),
{
    me.proceed()
}

fn recv_response_try_response<H: HeadParser>(me: &mut Call<RecvResponse>, host: &H, input: &[u8], allow_partial_redirect: bool) -> (r: Result<(usize, Option<Response>), Error>)
    requires
        old(me).inner.receiving(), old(me).inner.state.reader is None,
        old(me).inner.journal.grammar() == grammar(host),
    ensures
        me.inner.receiving(), me.inner.journal.grammar() == grammar(host),
        only_answered(old(me).inner, me.inner),
        r matches Ok(p) ==> (p.1 is None ==>
            me.inner == (Inner { await_100_continue: me.inner.await_100_continue, journal: me.inner.journal, ..old(me).inner })),
        r matches Ok(p) ==> p.0 <= input@.len() && (p.1 is None == me.inner.state.reader is None)
            && response_step(old(me).inner, me.inner, input@, p.0 as int, p.1, allow_partial_redirect),
        r is Err ==> me.inner == old(me).inner && me.inner.journal.kept(old(me).inner.journal),
{
    me.try_response(host, input, allow_partial_redirect)
}

fn recv_response_can_proceed(me: &Call<RecvResponse>) -> (r: bool)
    ensures r == me.inner.state.reader is Some,
{
    me.can_proceed()
}

fn recv_response_proceed(me: Call<RecvResponse>) -> (r: Option<RecvResponseResult>)
    requires me.inner.receiving(),
    ensures
        r is None ==> me.inner.state.reader is None,
        r matches Some(RecvResponseResult::RecvBody(c)) ==> c.inner.reading()
            && c.inner == (Inner { close_reason: c.inner.close_reason, ..me.inner }) && !complete(me.inner.s().framing, me.inner.s().raw),
        r matches Some(RecvResponseResult::Redirect(c)) ==> c.inner.over() && redirects(me.inner.s().last.unwrap().head.status)
            && c.inner.journal.did(me.inner.journal, Event::Over(!c.inner.closes()))
            && c.inner == (Inner { journal: c.inner.journal, ..me.inner }) && complete(me.inner.s().framing, me.inner.s().raw),
        r matches Some(RecvResponseResult::Cleanup(c)) ==> c.inner.over() && !redirects(me.inner.s().last.unwrap().head.status)
            && c.inner.journal.did(me.inner.journal, Event::Over(!c.inner.closes()))
            && c.inner == (Inner { journal: c.inner.journal, ..me.inner }) && complete(me.inner.s().framing, me.inner.s().raw),
{
    me.proceed()
}

fn recv_response_force_recv_body(me: &mut Call<RecvResponse>)
    requires old(me).inner.receiving(), old(me).inner.state.reader is None,
    ensures
        me.inner.receiving(), me.inner.state.reader is None,
        me.inner == (Inner { force_recv_body: true, journal: me.inner.journal, ..old(me).inner }),
        me.inner.journal.did(old(me).inner.journal, Event::Force),
{
    me.force_recv_body()
}

fn recv_body_read(me: &mut Call<RecvBody>, input: &[u8], output: &mut [u8]) -> (r: Result<(usize, usize), Error>)
    requires old(me).inner.reading(),
    ensures
        output@.len() == old(output)@.len(),
        me.inner == (Inner { state: BodyState { reader: me.inner.state.reader, ..old(me).inner.state }, journal: me.inner.journal, ..old(me).inner }),
        r matches Ok(n) ==> n.0 <= input@.len() && n.1 <= output@.len() && me.inner.reading()
            && body_step(old(me).inner.journal, me.inner.journal, input@.take(n.0 as int), output@.take(n.1 as int)),
        r is Err ==> me.inner.journal.kept(old(me).inner.journal) && me.inner.state.reader is Some && me.inner.state.reader.unwrap().unfinished(),
{
    me.read(input, output)
}

fn recv_body_stop_on_chunk_boundary(me: &mut Call<RecvBody>, enabled: bool)
    requires old(me).inner.reading(),
    ensures
        me.inner.reading(), me.inner.journal.kept(old(me).inner.journal),
        me.inner == (Inner { state: BodyState { stop_on_chunk_boundary: enabled, ..old(me).inner.state }, ..old(me).inner }),
{
    me.stop_on_chunk_boundary(enabled)
}

fn recv_body_is_on_chunk_boundary(me: &Call<RecvBody>) -> (r: bool)
    requires me.inner.reading(),
    ensures r == (me.inner.s().framing is Chunked && decode(me.inner.s().raw).pos is Size),
{
    me.is_on_chunk_boundary()
}

fn recv_body_body_mode(me: &Call<RecvBody>) -> (r: BodyMode)
    requires me.inner.reading(),
    ensures match me.inner.s().framing {
        Framing::Empty => r is NoBody,
        Framing::Length(n) => r matches BodyMode::LengthDelimited(left) && me.inner.s().raw.len() + left == n,
        Framing::Chunked => r is Chunked,
        Framing::UntilClose => r is CloseDelimited,
    },
{
    me.body_mode()
}

fn recv_body_can_proceed(me: &Call<RecvBody>) -> (r: bool)
    requires me.inner.reading(),
    ensures r == (complete(me.inner.s().framing, me.inner.s().raw) || me.inner.s().framing is UntilClose),
{
    me.can_proceed()
}

fn recv_body_is_ended_chunked(me: &Call<RecvBody>) -> (r: bool)
    requires me.inner.reading(),
    ensures r == (me.inner.s().framing is Chunked && (decode(me.inner.s().raw).pos is Trailer || decode(me.inner.s().raw).pos is End)),
{
    me.is_ended_chunked()
}

fn recv_body_proceed(me: Call<RecvBody>) -> (r: Option<RecvBodyResult>)
    requires me.inner.reading(),
    ensures
        r is None ==> !complete(me.inner.s().framing, me.inner.s().raw) && !(me.inner.s().framing is UntilClose),
        r matches Some(RecvBodyResult::Redirect(c)) ==> c.inner.over() && redirects(me.inner.s().last.unwrap().head.status)
            && c.inner.journal.did(me.inner.journal, Event::Over(!c.inner.closes())) && c.inner == (Inner { journal: c.inner.journal, ..me.inner }),
        r matches Some(RecvBodyResult::Cleanup(c)) ==> c.inner.over() && !redirects(me.inner.s().last.unwrap().head.status)
            && c.inner.journal.did(me.inner.journal, Event::Over(!c.inner.closes())) && c.inner == (Inner { journal: c.inner.journal, ..me.inner }),
{
    me.proceed()
}

fn redirect_as_new_call<F: Fn(&Uri, &HeaderValue) -> Result<Uri, Error>>(me: &mut Call<Redirect>, redirect_auth_headers: RedirectAuthHeaders, join: &F) -> (r: Result<Option<Call<Prepare>>, Error>)
    requires old(me).inner.over(), forall|u: &Uri, v: &HeaderValue| call_requires(*join, (u, v)),
    ensures
        me.inner.over(), me.inner.journal.kept(old(me).inner.journal), me.inner.close_reason == old(me).inner.close_reason,
        !(r matches Ok(Some(_))) ==> me.inner == old(me).inner,
        r matches Ok(Some(c)) ==> c.inner.prepared()
            && c.inner.await_100_continue == asks_continue(c.inner.request.request.headers.0@)
            && (if needs_body(c.inner.request.request.method) { c.inner.state.writer.mode is Chunked } else { c.inner.state.writer.mode is None })
            && c.inner.request.headers@.len() == 0 && c.inner.journal.grammar() == me.inner.journal.grammar()
            && c.inner.journal.received@@.len() == 0 && c.inner.journal.sent@@.len() == 0
            && no_body(c.inner.request.request.headers@) && lines_ok(c.inner.request.request.headers.0@)
            // the new target is what the host makes of the old one and the response's last Location line
            && (exists|v: &HeaderValue| fields::last_line(me.inner.s().last.unwrap().head.fields, Name::Location) == Some(v@)
                && #[trigger] call_ensures(*join, (&old(me).inner.request.request.uri, v), Ok(c.inner.request.request.uri)))
            && c.inner.request.request.version == old(me).inner.request.request.version
            && follows(me.inner.s().last.unwrap().head.status, old(me).inner.request.request.method, c.inner.request.request.method)
            && c.inner.request.request.headers.0@ == carried(old(me).inner.request.request.headers.0@,
                redirect_auth_headers is SameHost && trusts(old(me).inner.request.request.uri, c.inner.request.request.uri)),
{
    me.as_new_call(redirect_auth_headers, join)
}

fn redirect_status(me: &Call<Redirect>) -> (r: StatusCode)
    requires me.inner.over(),
    ensures r@ == me.inner.s().last.unwrap().head.status,
{
    me.status()
}

fn redirect_must_close_connection(me: &Call<Redirect>) -> (r: bool)
    requires me.inner.over(),
    ensures me.inner.s().over == Some(!r),
{
    me.must_close_connection()
}

fn redirect_close_reason(me: &Call<Redirect>) -> (r: Option<CloseReason>)
    ensures r is Some == me.inner.closes(),
{
    me.close_reason()
}

fn redirect_proceed(me: Call<Redirect>) -> (r: Call<Cleanup>)
    requires me.inner.over(),
    ensures r.inner == me.inner,
{
    me.proceed()
}

fn cleanup_must_close_connection(me: &Call<Cleanup>) -> (r: bool)
    requires me.inner.over(),
    ensures me.inner.s().over == Some(!r),
{
    me.must_close_connection()
}

fn cleanup_close_reason(me: &Call<Cleanup>) -> (r: Option<CloseReason>)
    ensures r is Some == me.inner.closes(),
{
    me.close_reason()
}

// ---- what the contracts are written with ----

/// A change to one of these definitions fails here.
proof fn journals_fixed(i: Inner, j: Journal, old: Journal, e: Event, b: Bytes)
    ensures
        i.s() == replay::<P>(i.journal.log@@), j.state() == replay::<P>(j.log@@), j.grammar() == j.log@.consts(),
        i.closes() == (i.close_reason@.len() > 0),
        gained(e) == (match takes(e) { Some(b) => seq![b], None => Seq::empty() }),
        j.io_ok() == (j.received@@ == rx(j.log@@) && j.input@@ == j.received@@ && j.sent@@ == tx(j.log@@) && j.output@@ == j.sent@@),
        j.inv() == {
            &&& j.log@.start() == initial() && log_inv::<P>(j.log@@, j.grammar()) && valid::<P>(j.log@@)
            &&& wf::<P>(j.log@@) && j.io_ok() && fully_closed::<P>(j.log@@) && j.log@.perm() is None
        },
        j.did(old, e) == {
            &&& j.inv() && j.grammar() == old.grammar()
            &&& j.state() == advance(old.state(), e)
            &&& recvd_gains(old.received@@, j.received@@, gained(e))
            &&& sent_gains(old.sent@@, j.sent@@, outputs(old.state(), e))
            &&& log_grows::<P>(old.log@@, j.log@@)
        },
        j.kept(old) ==> j == old,
        j.refused(old, b) == exists|k: int, h: Head| 0 <= k <= b.len() && #[trigger] j.did(old, Event::Refuse(b.take(k), h)),
{
}

proof fn steps_fixed(a: Inner, z: Inner, taken: Bytes, n: int, given: Option<Response>, allowed: bool, data: Bytes)
    ensures
        response_step(a, z, taken, n, given, allowed) == match given {
            None => z.journal.kept(a.journal) && taken.take(n).len() == 0
                || exists|h: Head| #[trigger] z.journal.did(a.journal, Event::Interim(taken.take(n), h)),
            Some(r) => allowed && taken.take(n) == taken && cut_ok(a.journal.grammar(), taken, r@) && z.journal.did(a.journal, Event::Cut(taken, r@))
                || exists|f: Framing| #[trigger] z.journal.did(a.journal, Event::Final(taken.take(n), r@, f)),
        },
        only_answered(a, z) == (z == (Inner {
            await_100_continue: z.await_100_continue, close_reason: z.close_reason, status: z.status, location: z.location,
            journal: z.journal, state: BodyState { reader: z.state.reader, ..a.state }, ..a
        })),
        settled(a, z) == {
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
        },
        a.request@ == (framing::Req { method: a.request.request.method@, version: a.request.request.version@,
            fields: super::http::fields(a.request.headers@ + a.request.request.headers.0@) }),
        body_step(a.journal, z.journal, taken, data) == {
            ||| taken.len() == 0 && data.len() == 0 && z.journal.kept(a.journal)
            ||| {
                &&& z.journal.did(a.journal, Event::Body(taken))
                &&& z.journal.sent@@ == a.journal.sent@@.push(Msg::Data(data))
                &&& z.journal.state().body == a.journal.state().body + data
            }
        },
{
}

proof fn values_fixed(n: u16, v: HeaderValue, m: HeaderMap, h: HeaderName, u: Uri, w: Uri, before: Method, after: Method, k: nat)
    ensures
        StatusCode(n)@ == n, v@ == v.0@, m@ == super::http::fields(m.0@),
        well_named(h) == !(h matches HeaderName::Other(t) && reserved(t@)),
        redirects(k) == (300 <= k <= 399 && k != 304),
        follows(k, before, after) == (after == if k == 307 || k == 308 || before is HEAD || before is QUERY && (k == 301 || k == 302) { before } else { Method::GET }),
        may_have_body(before) == !(before is HEAD || before is CONNECT),
        needs_body(before) == (before is POST || before is PUT || before is PATCH || before is QUERY),
        chunks_fit(k, n as nat) == ((k / 10240) * 10248 + (if k % 10240 > 0 { k % 10240 + 8 } else { 0 }) <= n),
        trusts(u, w) == ((u.host is Some == w.host is Some) && (u.host is Some ==> u.host.unwrap()@ == w.host.unwrap()@)
            && (u.https == w.https || w.https == Some(true))),
{
}

/// How a body is written, and where a reader or a writer stands.
proof fn bodies_fixed(a: BodyWriter, z: BodyWriter, input: Bytes, used: int, sent: Bytes, given: Bytes, c: Chunk, f: Framing, r: BodyReader)
    ensures
        writes_on(a, z, input, used, sent) == match a.mode {
            SenderMode::None => false,
            SenderMode::Sized(left) => sent == input.take(used) && z.mode == SenderMode::Sized((left - used) as u64) && z.ended == (a.ended || used == left),
            SenderMode::Chunked => z.mode is Chunked && if input.len() == 0 {
                used == 0 && (z.ended == a.ended && sent.len() == 0 || !a.ended && z.ended && sent == last_chunk())
            } else {
                z.ended == a.ended && in_chunks(sent, input.take(used))
            },
        },
        last_chunk() == seq![0x30u8, 0x0d, 0x0a, 0x0d, 0x0a],
        in_chunks(sent, given) == exists|cs: Seq<Chunk>| sent == #[trigger] chunks_bytes(cs) && content(cs) == given
            && forall|i: int| 0 <= i < cs.len() ==> strict(#[trigger] cs[i]),
        strict(c) == (c.data.len() > 0 && chunked::all_hex(c.line) && chunked::hex(c.line) == c.data.len()),
        a.body_left() == (a.mode is Chunked || (a.mode matches SenderMode::Sized(n) && n > 0)),
        fresh(a, f) == match a.mode {
            SenderMode::None => f is Empty,
            SenderMode::Sized(n) => f == Framing::Length(n as nat) && (a.ended ==> n == 0),
            SenderMode::Chunked => f is Chunked && !a.ended,
        },
        r.unfinished() == (r matches BodyReader::Chunked(d) && !(d is Ended)),
{
    assert(decode(Seq::empty()).pos is Size);
}

/// The lines the client adds.
proof fn additions_fixed(q: Request, v: Seq<Line>, chunked: bool, a: AmendedRequest, b: AmendedRequest, u: Uri, n: nat, k: int, w: Bytes, key: HeaderName)
    ensures
        completes(a, b, chunked) == {
            &&& b.request == a.request
            &&& a.headers@.len() <= b.headers@.len() && b.headers@.take(a.headers@.len() as int) == a.headers@
            &&& plain(b.headers@.skip(a.headers@.len() as int)) == added(a.request, a.headers@ + a.request.headers.0@, chunked)
        },
        added(q, v, chunked) == (if has_line(v, header::HOST) { Seq::empty() }
            else if q.method is CONNECT { if q.uri.authority is Some { seq![(HeaderName::HOST, q.uri.authority.unwrap()@)] } else { Seq::empty() } }
            else if q.uri.host is Some { seq![(HeaderName::HOST, host_text(q.uri))] } else { Seq::empty() })
            + (if q.uri.authority is Some && !(q.method is CONNECT) && q.uri.userinfo is Some && !has_line(v, header::AUTHORIZATION) {
                seq![(HeaderName::AUTHORIZATION, basic_text(q.uri))]
            } else { Seq::empty() })
            + (if chunked && declares_nothing(super::http::fields(v)) { seq![(HeaderName::TRANSFER_ENCODING, fields::chunked_token())] } else { Seq::empty() }),
        plain(v).len() == v.len(), forall|i: int| 0 <= i < v.len() ==> #[trigger] plain(v)[i] == (v[i].0, v[i].1@),
        has_line(v, key) == exists|i: int| 0 <= i < v.len() && (#[trigger] v[i]).0.same(key),
        key.same(header::HOST) == (key is HOST), key.same(header::AUTHORIZATION) == (key is AUTHORIZATION),
        host_text(u) == match u.port {
            Some(p) => if p == (if u.https == Some(true) { 443u16 } else { 80u16 }) { u.host.unwrap()@ } else { u.host.unwrap()@.push(0x3a) + digits(p as nat) },
            None => u.host.unwrap()@,
        },
        digits(n) == (if n >= 10 { digits(n / 10) } else { Seq::empty() }).push((0x30 + n % 10) as u8),
        basic_text(u) == seq![0x42u8, 0x61, 0x73, 0x69, 0x63, 0x20] + base64(u.userinfo.unwrap().0@.push(0x3a) + u.userinfo.unwrap().1@),
        base64(Seq::empty()) == Seq::<u8>::empty(),
        w.len() == 1 ==> base64(w) == seq![letter(w[0] as int / 4), letter((w[0] as int % 4) * 16), 0x3d, 0x3d],
        w.len() == 2 ==> base64(w) == seq![letter(w[0] as int / 4), letter((w[0] as int % 4) * 16 + w[1] as int / 16), letter((w[1] as int % 16) * 4), 0x3d],
        w.len() >= 3 ==> base64(w) == seq![letter(w[0] as int / 4), letter((w[0] as int % 4) * 16 + w[1] as int / 16),
            letter((w[1] as int % 16) * 4 + w[2] as int / 64), letter(w[2] as int % 64)] + base64(w.skip(3)),
        letter(k) == (if k < 26 { (0x41 + k) as u8 } else if k < 52 { (0x61 + k - 26) as u8 } else if k < 62 { (0x30 + k - 52) as u8 } else if k == 62 { 0x2b } else { 0x2f }),
{
    if 0 < w.len() <= 2 { assert(base64(w) =~= base64(w).take(4)); }
    if w.len() == 3 { assert(w.skip(3) =~= Seq::empty()); }
}

proof fn lines_fixed(l: Line, v: Seq<Line>, key: HeaderName, auth: bool)
    ensures
        line_ok(l) == (well_named(l.0) && (l.0@ is TransferEncoding ==>
            (fields::last_of(fields::split(l.1@)) matches Some(e) && fields::same_token(e, fields::chunked_token())))),
        lines_ok(v) == forall|i: int| 0 <= i < v.len() ==> line_ok(#[trigger] v[i]),
        without(Seq::empty(), key) == Seq::<Line>::empty(),
        without(v.push(l), key) == if l.0.same(key) { without(v, key) } else { without(v, key).push(l) },
        l.0.same(header::COOKIE) == (l.0 is COOKIE), l.0.same(header::AUTHORIZATION) == (l.0 is AUTHORIZATION),
        l.0.same(header::CONTENT_LENGTH) == (l.0 is CONTENT_LENGTH), l.0.same(header::TRANSFER_ENCODING) == (l.0 is TRANSFER_ENCODING),
        carried(v, auth) == without(without(without(if auth { v } else { without(v, header::AUTHORIZATION) }, header::COOKIE),
            header::CONTENT_LENGTH), header::TRANSFER_ENCODING),
        no_body(super::http::fields(v)) == (!fields::has(super::http::fields(v), Name::ContentLength) && !fields::has(super::http::fields(v), Name::TransferEncoding)),
        asks_continue(v) == exists|i: int| 0 <= i < v.len() && (#[trigger] v[i]).0 is EXPECT && fields::line_lists(v[i].1@, continue_token()),
        continue_token() == seq![0x31u8, 0x30, 0x30, 0x2d, 0x63, 0x6f, 0x6e, 0x74, 0x69, 0x6e, 0x75, 0x65],
        declares_nothing(super::http::fields(v)) == (!fields::has(super::http::fields(v), Name::ContentLength) && !fields::has(super::http::fields(v), Name::TransferEncoding)),
{
    assert(v.push(l).drop_last() =~= v);
}

// ---- the host's contract ----

/// `HeadParser`, stated a second time: this is what is asked of the host, no less and no more.
trait Host {
    spec fn head(&self, b: Bytes) -> Option<RawHead>;

    spec fn partial(&self, b: Bytes) -> Option<RawHead>;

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

struct AsParser<R>(R);

/// Any host that keeps `Host` will do: `HeadParser` asks no more.
impl<R: Host> HeadParser for AsParser<R> {
    closed spec fn head(&self, b: Bytes) -> Option<RawHead> { self.0.head(b) }

    closed spec fn partial(&self, b: Bytes) -> Option<RawHead> { self.0.partial(b) }

    fn parse(&self, input: &[u8], max_headers: usize) -> (r: Result<Status, Error>) { self.0.parse(input, max_headers) }
}

struct AsHost<H>(H);

/// And it asks no less.
impl<H: HeadParser> Host for AsHost<H> {
    closed spec fn head(&self, b: Bytes) -> Option<RawHead> { self.0.head(b) }

    closed spec fn partial(&self, b: Bytes) -> Option<RawHead> { self.0.partial(b) }

    fn parse(&self, input: &[u8], max_headers: usize) -> (r: Result<Status, Error>) { self.0.parse(input, max_headers) }
}

fn copied(b: &Vec<u8>) -> (r: Vec<u8>)
    ensures r@ == b@,
{
    HeaderValue::from_slice(b.as_slice()).0
}

/// The last entry for exactly these octets that has what a head must have.
spec fn entry(v: Seq<(Vec<u8>, Parsed)>, b: Bytes) -> Option<RawHead>
    decreases v.len(),
{
    if v.len() == 0 { None }
    else if v.last().0@ == b && v.last().1.version is Some && v.last().1.code is Some { Some(v.last().1@) }
    else { entry(v.drop_last(), b) }
}

fn same_octets(a: &[u8], b: &[u8]) -> (r: bool)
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

fn find(v: &Vec<(Vec<u8>, Parsed)>, b: &[u8]) -> (r: Option<Parsed>)
    ensures
        r is None ==> entry(v@, b@) is None,
        r matches Some(p) ==> p.version is Some && p.code is Some && entry(v@, b@) == Some(p@),
{
    let mut i: usize = v.len();
    proof { assert(v@.take(i as int) =~= v@); }
    while i > 0
        invariant i <= v@.len(), entry(v@.take(i as int), b@) == entry(v@, b@),
        decreases i,
    {
        i -= 1;
        proof { assert(v@.take(i + 1).drop_last() =~= v@.take(i as int)); assert(v@.take(i + 1).last() == v@[i as int]); }
        if same_octets(v[i].0.as_slice(), b) && v[i].1.version.is_some() && v[i].1.code.is_some() {
            return Some(same_parsed(&v[i].1));
        }
    }
    None
}

fn same_parsed(p: &Parsed) -> (r: Parsed)
    ensures r.version == p.version, r.code == p.code, r@ == p@,
{
    let mut headers: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let mut i: usize = 0;
    while i < p.headers.len()
        invariant
            i <= p.headers@.len(), headers@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] headers@[j]).0@ == p.headers@[j].0@ && headers@[j].1@ == p.headers@[j].1@,
        decreases p.headers@.len() - i,
    {
        headers.push((copied(&p.headers[i].0), copied(&p.headers[i].1)));
        i += 1;
    }
    proof { assert(super::parser::raw_lines(headers@) =~= super::parser::raw_lines(p.headers@)); }
    Parsed { version: p.version, code: p.code, headers }
}

/// A parser that knows any heads and any starts of heads, says of each whatever it is told, and may fail. It keeps
/// `Host`'s contract, so that contract can be met, and promises nothing about which octets are a head, what one says, how two of
/// them compare, or that a parse succeeds.
struct Table { heads: Vec<(Vec<u8>, Parsed)>, starts: Vec<(Vec<u8>, Parsed)>, fails: bool }

impl Host for Table {
    closed spec fn head(&self, b: Bytes) -> Option<RawHead> { if b.len() > 0 { entry(self.heads@, b) } else { None } }

    closed spec fn partial(&self, b: Bytes) -> Option<RawHead> { entry(self.starts@, b) }

    fn parse(&self, input: &[u8], max_headers: usize) -> (r: Result<Status, Error>) {
        if self.fails { return Err(Error::HttpParseFail); }
        let mut n: usize = 0;
        while n < input.len()
            invariant n <= input@.len(), forall|k: int| 0 <= k <= n ==> self.head(#[trigger] input@.take(k)) is None,
            decreases input@.len() - n,
        {
            n += 1;
            let start = &input[..n];
            proof { assert(start@ =~= input@.take(n as int)); }
            if let Some(p) = find(&self.heads, start) { return Ok(Status::Complete(n, p)); }
        }
        if input.len() > 0 {
            if let Some(p) = find(&self.starts, input) { return Ok(Status::Partial(p)); }
        }
        Ok(Status::Partial(Parsed { version: None, code: None, headers: Vec::new() }))
    }
}

} // verus!
