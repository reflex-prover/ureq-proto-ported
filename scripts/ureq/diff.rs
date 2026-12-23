// Drive the Verus-compiled port and the pinned upstream crate side by side, on the same random exchanges.
//
// Inputs that reach one of the port's fixes are left out (docs/ghost-log/ureq/findings.md).
use http::{HeaderMap as HMap, HeaderName as HName, HeaderValue as HValue, Method as HMethod, Uri as HUri, Version as HVersion};
use ureq_port::ports::ureq as port;
use ureq_proto::client as up;
use port::client as pc;
use port::error::Error;
use port::http::{HeaderMap, HeaderName, HeaderValue, Method, Uri, Version};
use port::parser::{HeadParser, Parsed, Status};

// ---- the host: the same httparse upstream calls ----

struct Host;

impl HeadParser for Host {
    // specification functions: never called
    fn head(&self, _: vstd::seq::Seq<u8>) -> Option<port::parser::RawHead> { unreachable!() }
    fn partial(&self, _: vstd::seq::Seq<u8>) -> Option<port::parser::RawHead> { unreachable!() }

    fn parse(&self, input: &[u8], max_headers: usize) -> Result<Status, Error> {
        let mut slots = vec![httparse::EMPTY_HEADER; max_headers];
        let mut r = httparse::Response::new(&mut slots);
        let done = match r.parse(input) {
            Ok(v) => v,
            Err(httparse::Error::TooManyHeaders) => return Err(Error::HttpParseTooManyHeaders),
            Err(_) => return Err(Error::HttpParseFail),
        };
        let p = Parsed {
            version: r.version,
            code: r.code,
            headers: r.headers.iter().map(|h| (h.name.as_bytes().to_vec(), h.value.to_vec())).collect(),
        };
        Ok(match done {
            httparse::Status::Complete(n) => Status::Complete(n, p),
            httparse::Status::Partial => Status::Partial(p),
        })
    }
}

// ---- conversions ----

fn name(n: &HName) -> HeaderName {
    HeaderName::from_bytes(n.as_str().as_bytes()).unwrap()
}
fn value(v: &HValue) -> HeaderValue {
    HeaderValue(v.as_bytes().to_vec())
}
fn method(m: &HMethod) -> Method {
    match m.as_str() {
        "GET" => Method::GET,
        "HEAD" => Method::HEAD,
        "POST" => Method::POST,
        "PUT" => Method::PUT,
        "DELETE" => Method::DELETE,
        "CONNECT" => Method::CONNECT,
        "OPTIONS" => Method::OPTIONS,
        "TRACE" => Method::TRACE,
        "PATCH" => Method::PATCH,
        "QUERY" => Method::QUERY,
        s => Method::Extension(s.bytes().rev().fold(0, |a, b| a * 256 + b as u64)),
    }
}
fn version(v: HVersion) -> Version {
    if v == HVersion::HTTP_10 { Version::HTTP_10 } else { Version::HTTP_11 }
}
fn uri(u: &HUri) -> Uri {
    let userinfo = u.authority().and_then(|a| a.as_str().rsplit_once('@')).map(|(i, _)| {
        let (user, pass) = i.split_once(':').unwrap_or((i, ""));
        (user.as_bytes().to_vec(), pass.as_bytes().to_vec())
    });
    Uri {
        https: u.scheme_str().map(|s| s == "https"),
        authority: u.authority().map(|a| a.as_str().as_bytes().to_vec()),
        host: u.host().map(|h| h.as_bytes().to_vec()),
        port: u.port_u16(),
        userinfo,
        path_and_query: u.path_and_query().map(|p| p.as_str().as_bytes().to_vec()),
    }
}
fn request(r: &http::Request<()>) -> port::http::Request {
    port::http::Request {
        method: method(r.method()),
        uri: uri(r.uri()),
        version: version(r.version()),
        headers: HeaderMap(r.headers().iter().map(|(k, v)| (name(k), value(v))).collect()),
    }
}
// The lines of a map, by name; the order of the lines of one name is kept.
fn lines(m: &HMap) -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut v: Vec<_> = m.iter().map(|(k, v)| (k.as_str().as_bytes().to_vec(), v.as_bytes().to_vec())).collect();
    v.sort_by(|a, b| a.0.cmp(&b.0));
    v
}
fn port_lines(m: &HeaderMap) -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut v: Vec<_> = m.0.iter().map(|(k, v)| (k.text().0.to_ascii_lowercase(), v.0.clone())).collect();
    v.sort_by(|a, b| a.0.cmp(&b.0));
    v
}
// An error by its variant.
fn kind(e: &dyn std::fmt::Debug) -> String {
    format!("{e:?}").split(|c: char| !c.is_alphanumeric()).next().unwrap().to_string()
}
fn same<A, B>(what: &str, a: Result<A, ureq_proto::Error>, b: Result<B, Error>) -> Option<(A, B)> {
    match (a, b) {
        (Ok(a), Ok(b)) => Some((a, b)),
        (Err(a), Err(b)) => {
            assert_eq!(kind(&a), kind(&b), "{what}");
            None
        }
        (a, b) => panic!("{what}: upstream {:?}, port {:?}", a.err(), b.err()),
    }
}

// ---- random exchanges ----

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() >> 11) as usize % n
    }
    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }
    fn pick<T: Clone>(&mut self, v: &[T]) -> T {
        v[self.below(v.len())].clone()
    }
}

#[derive(Default, Debug)]
struct Seen {
    runs: usize,
    errors: usize,
    interims: usize,
    finals: usize,
    cuts: usize,
    refused: usize,
    chunked: usize,
    sized: usize,
    until_close: usize,
    redirects: usize,
    reusable: usize,
    closed: usize,
}

fn some_request(r: &mut Rng) -> http::Request<()> {
    let m = r.pick(&["GET", "GET", "HEAD", "POST", "POST", "PUT", "DELETE", "CONNECT", "OPTIONS", "PATCH", "QUERY", "PROPFIND"]);
    let u = if m == "CONNECT" { "a.test:443" } else {
        r.pick(&["http://a.test/x", "https://a.test:8443/x?q=1", "http://user:pw@a.test/", "http://a.test?q", "http://u@a.test:80/a/b", "https://a.test:443/"])
    };
    let mut b = http::Request::builder().method(m).uri(u);
    let body = matches!(m, "POST" | "PUT" | "PATCH" | "QUERY");
    let mut old = r.one_in(8);
    match r.below(if body { 6 } else { 14 }) {
        0 | 1 => b = b.header("content-length", r.pick(&["0", "5", "12", " 7 ", "x", ""])),
        2 => { b = b.header("transfer-encoding", r.pick(&["chunked", "gzip, Chunked"])); old = false; }
        3 => { b = b.header("content-length", "3").header("content-length", "3"); }
        4 if body => { old = false; }
        _ => { old = old && !body; }
    }
    if old { b = b.version(HVersion::HTTP_10); }
    if r.one_in(4) { b = b.header("connection", r.pick(&["close", "keep-alive", "x, Close ,y", "closed"])); }
    if r.one_in(3) { b = b.header("expect", "100-Continue"); }
    if r.one_in(5) { b = b.header("host", r.pick(&["h.test", "other"])); }
    if r.one_in(9) { b = b.header("host", "again"); }
    if r.one_in(5) { b = b.header("authorization", "tok"); }
    if r.one_in(5) { b = b.header("cookie", "a=b").header("cookie", "c=d"); }
    b.body(()).unwrap()
}

fn some_interim(r: &mut Rng) -> Vec<u8> {
    let code = r.pick(&["100 Continue", "100 Continue", "102 Processing", "103 Early Hints"]);
    let extra = r.pick(&["", "", "Link: </a>\r\n"]);
    format!("HTTP/1.1 {code}\r\n{extra}\r\n").into_bytes()
}

// A final head and the octets after it.
fn some_final(r: &mut Rng) -> Vec<u8> {
    let old = r.one_in(6);
    let status = r.pick(&[200, 200, 200, 204, 304, 301, 302, 303, 307, 308, 404, 500, 101, 206, 99]);
    let mut h = format!("HTTP/1.{} {status:03} Some reason\r\n", if old { 0 } else { 1 });
    let mut body = Vec::new();
    match r.below(8) {
        0..=2 => {
            let n = r.below(40);
            h += &format!("Content-Length: {}\r\n", r.pick(&[format!("{n}"), format!("{n}, {n}"), format!(" {n} ")]));
            body.extend((0..n).map(|i| b'a' + (i % 26) as u8));
        }
        3..=5 if !old => {
            h += r.pick(&["Transfer-Encoding: chunked\r\n", "Transfer-Encoding: Chunked\r\nContent-Length: 4\r\n", "Transfer-Encoding: gzip\r\nTransfer-Encoding: chunked\r\n"]);
            for _ in 0..r.below(4) {
                let n = 1 + r.below(30);
                body.extend(format!("{}{}\r\n", r.pick(&[format!("{n:x}"), format!("{n:X}"), format!("00{n:x}")]), r.pick(&["", "", ";ext=1", " ;e"])).bytes());
                body.extend((0..n).map(|i| b'A' + (i % 26) as u8));
                body.extend(b"\r\n");
            }
            body.extend(r.pick(&["0\r\n\r\n", "0\r\n\r\n", "000;x\r\nTrailer: 1\r\nOther: 2\r\n\r\n", "zz\r\n", "5\r\nhello!\r\n", "0123456789012345678901\r\n"]).bytes());
        }
        6 => {
            h += r.pick(&["Content-Length: 5\r\nContent-Length: 6\r\n", "Content-Length: x\r\n", "Content-Length: 5, \r\n", "Content-Length: 99999999999999999999\r\n"]);
            body.extend(b"hello world");
        }
        _ => body.extend(b"until the close"),
    }
    if (300..400).contains(&status) || r.one_in(9) {
        for _ in 0..1 + r.below(2) { h += &format!("Location: {}\r\n", r.pick(&["/next", "http://b.test/y", "https://a.test/z?q", "", "../up"])); }
    }
    if r.one_in(3) { h += &format!("Connection: {}\r\n", r.pick(&["close", "Keep-Alive", "keep-alive, close", "upgrade"])); }
    if r.one_in(5) { h += "X-Empty:\r\nX-Y: z\r\n"; }
    let mut out = h.into_bytes();
    if !r.one_in(12) { out.extend(b"\r\n"); out.extend(body); }
    if r.one_in(12) { let n = r.below(out.len()); out.truncate(n); }
    out
}

// The server's stream arrives in pieces: how much of it is there so far.
struct Wire {
    all: Vec<u8>,
    at: usize,
    there: usize,
}
impl Wire {
    fn view(&self) -> &[u8] {
        &self.all[self.at..self.there]
    }
    // More octets arrive; false when there are none.
    fn more(&mut self, r: &mut Rng) -> bool {
        let left = self.all.len() - self.there;
        self.there += if left == 0 { 0 } else { 1 + r.below(left.min(60)) };
        left > 0
    }
}

type Pair<S> = (up::Call<S>, pc::Call<<S as Twin>::Port>);
trait Twin { type Port; }
macro_rules! twins { ($($n:ident)*) => { $(impl Twin for up::state::$n { type Port = pc::state::$n; })* } }
twins!(Prepare SendRequest Await100 SendBody RecvResponse RecvBody Redirect Cleanup);

fn ghost<T>() -> vstd::prelude::Ghost<T> {
    vstd::prelude::Ghost::assume_new()
}

fn run(r: &mut Rng, seen: &mut Seen) {
    seen.runs += 1;
    let req = some_request(r);
    let Some(mut call) = same("new", up::Call::new(req.clone()), pc::Call::new(request(&req), ghost())) else { return };
    for _ in 0..3 {
        match exchange(call, r, seen) {
            Some(next) => call = next,
            None => return,
        }
    }
}

// One exchange, up to the call a redirect leads to.
fn exchange((mut a, mut b): Pair<up::state::Prepare>, r: &mut Rng, seen: &mut Seen) -> Option<Pair<up::state::Prepare>> {
    if r.one_in(3) {
        let (k, v) = r.pick(&[("cookie", "z=1"), ("connection", "close"), ("connection", "x"), ("x-more", "1"), ("host", "set.test")]);
        same("header", a.header(k, v), b.header(name(&k.parse().unwrap()), value(&v.parse().unwrap())))?;
    }
    if r.one_in(6) { a.allow_non_standard_methods(true); b.allow_non_standard_methods(true); }
    if r.one_in(6) { a.absolute_form(true); b.absolute_form(true); }
    if r.one_in(9) { a.force_send_body(); b.force_send_body(); }
    let (mut a, mut b) = (a.proceed(), b.proceed());

    // the head, in buffers that may be too small
    let mut tries = 0;
    while !a.can_proceed() {
        assert!(!b.can_proceed());
        let n = if tries > 40 { 4096 } else { r.pick(&[10, 30, 60, 4096]) };
        let (mut x, mut y) = (vec![0; n], vec![0; n]);
        match same("write head", a.write(&mut x), b.write(&mut y)) {
            Some((i, j)) => assert_eq!((i, &x[..i]), (j, &y[..j]), "head"),
            None => { seen.errors += 1; if n == 4096 { return None; } }
        }
        tries += 1;
    }
    assert!(b.can_proceed());

    let mut all = Vec::new();
    for _ in 0..r.below(3) { all.extend(some_interim(r)); }
    all.extend(some_final(r));
    let mut wire = Wire { all, at: 0, there: 0 };

    let (a, b) = same("proceed", a.proceed(), b.proceed())?;
    let (a, b) = match (a.unwrap(), b.unwrap()) {
        (up::SendRequestResult::Await100(a), pc::SendRequestResult::Await100(b)) => match await_100(a, b, &mut wire, r, seen) {
            (Some(p), _) => send_body(p, r, seen),
            (_, p) => p.unwrap(),
        },
        (up::SendRequestResult::SendBody(a), pc::SendRequestResult::SendBody(b)) => send_body((a, b), r, seen),
        (up::SendRequestResult::RecvResponse(a), pc::SendRequestResult::RecvResponse(b)) => (a, b),
        _ => panic!("different states after the head"),
    };
    receive((a, b), &mut wire, r, seen)
}

fn await_100(mut a: up::Call<up::state::Await100>, mut b: pc::Call<pc::state::Await100>, wire: &mut Wire, r: &mut Rng, seen: &mut Seen)
    -> (Option<Pair<up::state::SendBody>>, Option<Pair<up::state::RecvResponse>>)
{
    while a.can_keep_await_100() {
        assert!(b.can_keep_await_100());
        if r.one_in(6) || !wire.more(r) { break; } // the timer
        if let Some((i, j)) = same("await 100", a.try_read_100(wire.view()), b.try_read_100(&Host, wire.view())) {
            assert_eq!(i, j, "await 100");
            seen.interims += (i > 0) as usize;
            wire.at += i;
        }
    }
    assert_eq!(a.can_keep_await_100(), b.can_keep_await_100());
    match (a.proceed().unwrap(), b.proceed().unwrap()) {
        (up::Await100Result::SendBody(a), pc::Await100Result::SendBody(b)) => (Some((a, b)), None),
        (up::Await100Result::RecvResponse(a), pc::Await100Result::RecvResponse(b)) => { seen.refused += 1; (None, Some((a, b))) }
        _ => panic!("different states after await 100"),
    }
}

fn send_body((mut a, mut b): Pair<up::state::SendBody>, r: &mut Rng, seen: &mut Seen) -> Pair<up::state::RecvResponse> {
    assert_eq!(a.is_chunked(), b.is_chunked());
    let mut tries = 0;
    while !a.can_proceed() {
        assert!(!b.can_proceed());
        let n = r.pick(&[40, 300, 10300, 30000]);
        assert_eq!(a.calculate_max_input(n), b.calculate_max_input(n));
        let mut input = vec![b'x'; r.pick(&[1, 2, 5, 25, 11000]).min(a.calculate_max_input(n))];
        if tries > 5 { input.clear(); }
        if tries > 6 { input = vec![b'y'; 1]; }
        tries += 1;
        if r.one_in(8) {
            if same("direct", a.consume_direct_write(1), b.consume_direct_write(1)).is_some() { continue; }
        }
        let (mut x, mut y) = (vec![0; n], vec![0; n]);
        match same("write body", a.write(&input, &mut x), b.write(&input, &mut y)) {
            Some((i, j)) => { assert_eq!(i, j, "body"); assert_eq!(x[..i.1], y[..j.1], "body octets"); }
            None => seen.errors += 1,
        }
    }
    assert!(b.can_proceed());
    same("after finish", a.write(b"z", &mut [0; 40]), b.write(b"z", &mut [0; 40]));
    (a.proceed().unwrap(), b.proceed().unwrap())
}

fn receive((mut a, mut b): Pair<up::state::RecvResponse>, wire: &mut Wire, r: &mut Rng, seen: &mut Seen) -> Option<Pair<up::state::Prepare>> {
    if r.one_in(12) { a.force_recv_body(); b.force_recv_body(); }
    let accept_cut = r.one_in(3);
    loop {
        let more = wire.more(r);
        // a caller accepts a cut head only once the server has closed the connection
        let cut = accept_cut && !more;
        let (x, y) = match same("response", a.try_response(wire.view(), cut), b.try_response(&Host, wire.view(), cut)) {
            Some(p) => p,
            None => { seen.errors += 1; return None; }
        };
        assert_eq!(x.0, y.0, "octets of the head");
        wire.at += x.0;
        match (x.1, y.1) {
            (None, None) => { seen.interims += (x.0 > 0) as usize; if !more && x.0 == 0 { return None; } }
            (Some(x), Some(y)) => {
                assert_eq!((x.status().as_u16(), version(x.version())), (y.status.0, y.version));
                assert_eq!(lines(x.headers()), port_lines(&y.headers));
                seen.finals += 1;
                seen.cuts += cut as usize;
                break;
            }
            _ => panic!("one side has a response"),
        }
    }
    assert!(a.can_proceed() && b.can_proceed());
    match (a.proceed().unwrap(), b.proceed().unwrap()) {
        (up::RecvResponseResult::RecvBody(a), pc::RecvResponseResult::RecvBody(b)) => read_body((a, b), wire, r, seen),
        (up::RecvResponseResult::Redirect(a), pc::RecvResponseResult::Redirect(b)) => redirect((a, b), r, seen),
        (up::RecvResponseResult::Cleanup(a), pc::RecvResponseResult::Cleanup(b)) => cleanup((a, b), seen),
        _ => panic!("different states after the response"),
    }
}

fn read_body((mut a, mut b): Pair<up::state::RecvBody>, wire: &mut Wire, r: &mut Rng, seen: &mut Seen) -> Option<Pair<up::state::Prepare>> {
    assert_eq!(format!("{:?}", a.body_mode()), format!("{:?}", b.body_mode()));
    match b.body_mode() {
        port::body::BodyMode::Chunked => seen.chunked += 1,
        port::body::BodyMode::LengthDelimited(_) => seen.sized += 1,
        _ => seen.until_close += 1,
    }
    if r.one_in(3) { a.stop_on_chunk_boundary(true); b.stop_on_chunk_boundary(true); }
    let mut idle = 0;
    while idle < 3 {
        let more = wire.more(r);
        let n = r.pick(&[1, 7, 64]);
        let (mut x, mut y) = (vec![0; n], vec![0; n]);
        let (i, j) = match same("read", a.read(wire.view(), &mut x), b.read(wire.view(), &mut y)) {
            Some(p) => p,
            None => { seen.errors += 1; return None; }
        };
        assert_eq!(i, j, "read");
        assert_eq!(x[..i.1], y[..i.1], "content");
        assert_eq!((a.can_proceed(), a.is_on_chunk_boundary(), a.is_ended_chunked()), (b.can_proceed(), b.is_on_chunk_boundary(), b.is_ended_chunked()));
        wire.at += i.0;
        idle = if more || i.0 > 0 { 0 } else { idle + 1 };
    }
    if !a.can_proceed() {
        assert!(b.proceed().is_none());
        return None;
    }
    match (a.proceed().unwrap(), b.proceed().unwrap()) {
        (up::RecvBodyResult::Redirect(a), pc::RecvBodyResult::Redirect(b)) => redirect((a, b), r, seen),
        (up::RecvBodyResult::Cleanup(a), pc::RecvBodyResult::Cleanup(b)) => cleanup((a, b), seen),
        _ => panic!("different states after the body"),
    }
}

fn redirect((mut a, mut b): Pair<up::state::Redirect>, r: &mut Rng, seen: &mut Seen) -> Option<Pair<up::state::Prepare>> {
    seen.redirects += 1;
    assert_eq!(a.must_close_connection(), b.must_close_connection());
    assert_eq!(a.status().as_u16(), b.status().0);
    let keep = r.one_in(2);
    let x = a.as_new_call(if keep { up::RedirectAuthHeaders::SameHost } else { up::RedirectAuthHeaders::Never });
    // the target is the host's: the port is given upstream's
    let target = x.as_ref().ok().and_then(|c| c.as_ref()).map(|c| c.uri().clone());
    let refused = matches!(x, Err(ureq_proto::Error::BadLocationHeader(_)));
    let join = |_: &Uri, _: &HeaderValue| match &target {
        Some(u) => Ok(uri(u)),
        None if refused => Err(Error::BadLocationHeader),
        None => Ok(uri(&"http://unused.test/".parse().unwrap())),
    };
    let y = b.as_new_call(if keep { pc::RedirectAuthHeaders::SameHost } else { pc::RedirectAuthHeaders::Never }, &join);
    let next = same("redirect", x, y);
    cleanup((a.proceed(), b.proceed()), seen);
    match next? {
        (None, None) => None,
        (Some(x), Some(y)) => {
            assert_eq!(method(x.method()), *y.method());
            // left out: the exchange ends here
            if x.headers().contains_key("transfer-encoding") { return None; }
            assert_eq!(lines(x.headers()), port_lines(y.headers()));
            // `HeaderMap::remove` moves the last name into the gap, which the port's list does not: go on with the
            // port's call made again in upstream's order.
            let mut again = http::Request::new(());
            *again.method_mut() = x.method().clone();
            *again.uri_mut() = x.uri().clone();
            *again.version_mut() = x.version();
            *again.headers_mut() = x.headers().clone();
            Some((x, pc::Call::new(request(&again), ghost()).unwrap()))
        }
        _ => panic!("one side follows the redirect"),
    }
}

// `CloseReason::explain`, which the port leaves out.
fn explain(r: port::close_reason::CloseReason) -> &'static str {
    use port::close_reason::CloseReason as R;
    match r {
        R::UnreadRequestBody => "request body was not fully received",
        R::ClientConnectionClose => "client sent Connection: close",
        R::ServerConnectionClose => "server sent Connection: close",
        R::Http10DefaultClose => "server sent HTTP/1.0 without keep-alive",
        R::Not100Continue => "non-100 response before body",
        R::ProtocolSwitch => "protocol switched via 101",
        R::ConnectTunnel => "protocol switched via CONNECT",
        R::CloseDelimitedBody => "response body is close delimited",
    }
}

fn cleanup((a, b): Pair<up::state::Cleanup>, seen: &mut Seen) -> Option<Pair<up::state::Prepare>> {
    assert_eq!(a.must_close_connection(), b.must_close_connection());
    assert_eq!(a.close_reason(), b.close_reason().map(explain));
    if a.must_close_connection() { seen.closed += 1 } else { seen.reusable += 1 }
    None
}

// ---- what the proof takes from the host (docs/ghost-log/ureq/host-contract.md) ----

// `HeadParser::parse` against its contract: a complete head is a complete head on its own, with the same parts and
// whatever follows, and no part of an incomplete one is complete.
fn host_contract(r: &mut Rng) {
    fn parts(s: &Status) -> (Option<usize>, Option<u8>, Option<u16>, Vec<(Vec<u8>, Vec<u8>)>) {
        let (n, p) = match s { Status::Complete(n, p) => (Some(*n), p), Status::Partial(p) => (None, p) };
        (n, p.version, p.code, p.headers.iter().map(|h| (h.0.clone(), h.1.clone())).collect())
    }
    let mut input = if r.one_in(3) { some_interim(r) } else { some_final(r) };
    if r.one_in(3) && !input.is_empty() { let i = r.below(input.len()); input[i] = r.pick(b"\r\n :,\x00\xffA1"); }
    if r.one_in(3) && !input.is_empty() { let n = r.below(input.len()); input.truncate(n); }
    match Host.parse(&input, 128) {
        Ok(s @ Status::Complete(..)) => {
            let whole = parts(&s);
            let n = whole.0.unwrap();
            assert!(0 < n && n <= input.len() && whole.1.is_some() && whole.2.is_some());
            assert_eq!(parts(&Host.parse(&input[..n], 128).unwrap()), whole);
            if let Ok(small) = Host.parse(&input[..n], 20) { assert_eq!(parts(&small), whole); }
            input.truncate(n);
            input.extend(b"\xff\r\n\r\nHTTP/1.1 200 OK\r\n\r\n");
            assert_eq!(parts(&Host.parse(&input, 128).unwrap()), whole);
        }
        Ok(Status::Partial(_)) => {
            for n in 0..=input.len() { assert!(!matches!(Host.parse(&input[..n], 128), Ok(Status::Complete(..)))); }
        }
        Err(_) => {}
    }
}

// The composed client of the top theorem, run: each kind of ending is reached, a reused connection among them.
fn composed() {
    use port::exec_bridge::{theorem_exec_ureq, Exchange, Op};
    let run = |request: http::Request<()>, scripts: Vec<(&str, Vec<Op>)>| {
        let xs = scripts.into_iter().map(|(s, ops)| Exchange {
            extra: vec![], allow_non_standard_methods: false, absolute_form: false, force_send_body: false,
            stream: s.as_bytes().to_vec(), ops,
        }).collect();
        let join = |_: &Uri, _: &HeaderValue| Ok(uri(&"http://b.test/".parse().unwrap()));
        let done = theorem_exec_ureq(&Host, &join, self::request(&request), xs);
        done.into_iter().map(|(_, o, _)| (o.used, o.body_out, o.response.map(|r| r.status.0), o.content, o.reuse)).collect::<Vec<_>>()
    };
    let asked = || vec![Op::WriteHead { room: 512 }, Op::Proceed];
    let read = |more: Vec<Op>| {
        let mut v = asked();
        v.extend([Op::Response { there: 9, allow_cut: false }, Op::Response { there: 999, allow_cut: false },
            Op::Response { there: 999, allow_cut: false }, Op::Proceed,
            Op::Read { there: 2, room: 9 }, Op::Read { there: 99, room: 2 }, Op::Read { there: 99, room: 9 }, Op::Read { there: 99, room: 9 }, Op::Proceed]);
        v.extend(more);
        v
    };
    let get = || http::Request::get("http://a.test/").body(()).unwrap();
    let sized = "HTTP/1.1 103 Early\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabcNEXT";
    assert_eq!(run(get(), vec![(sized, read(vec![]))]), [(sized.len() - 4, vec![], Some(200), b"abc".to_vec(), Some(true))]);
    let chunks = "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\nNEXT";
    assert_eq!(run(get(), vec![(chunks, read(vec![]))]), [(chunks.len() - 4, vec![], Some(200), b"abc".to_vec(), Some(true))]);
    let open = "HTTP/1.1 200 OK\r\n\r\nabc";
    assert_eq!(run(get(), vec![(open, read(vec![]))]), [(open.len(), vec![], Some(200), b"abc".to_vec(), Some(false))]);
    let upgraded = "HTTP/1.1 101 Switch\r\n\r\nabc";
    assert_eq!(run(get(), vec![(upgraded, read(vec![]))]), [(upgraded.len() - 3, vec![], Some(101), vec![], Some(false))]);
    let moved = "HTTP/1.1 302 Found\r\nLocation: /y\r\nContent-Length: 1\r\n\r\nm";
    let chain = run(get(), vec![(moved, read(vec![Op::Follow(pc::RedirectAuthHeaders::Never)])), (sized, read(vec![])), (sized, read(vec![]))]);
    assert_eq!(chain, [(moved.len(), vec![], Some(302), b"m".to_vec(), Some(true)), (sized.len() - 4, vec![], Some(200), b"abc".to_vec(), Some(true))]);
    let post = http::Request::post("http://a.test/").header("content-length", "2").body(()).unwrap();
    let mut ops = asked();
    ops.extend([Op::WriteBody { input: b"h".to_vec(), room: 9 }, Op::Direct { amount: 1 }, Op::Proceed]);
    ops.extend([Op::Response { there: 999, allow_cut: false }, Op::Proceed]);
    let none = "HTTP/1.1 204 None\r\n\r\n";
    assert_eq!(run(post, vec![(none, ops)]), [(none.len(), b"h".to_vec(), Some(204), vec![], Some(true))]);
}

fn main() {
    composed();
    for seed in 1..=200_000u64 { host_contract(&mut Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15))); }
    println!("httparse keeps the host contract, and the composed client reaches each ending");
    let mut seen = Seen::default();
    for seed in 1..=200_000u64 {
        let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(&mut r, &mut seen)));
        if let Err(e) = result {
            eprintln!("seed {seed}");
            std::panic::resume_unwind(e);
        }
    }
    println!("{seen:?}");
    let Seen { interims, finals, cuts, refused, chunked, sized, until_close, redirects, reusable, closed, .. } = seen;
    assert!([interims, finals, cuts, refused, chunked, sized, until_close, redirects, reusable, closed].iter().all(|n| *n > 500));
    println!("port and upstream agree");
}
