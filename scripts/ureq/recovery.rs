// What unmodified ureq-proto does on each group of error, retry and partial paths (docs/ghost-log/ureq/recovery-paths.md).
use http::{Method, Request, Version};
use ureq_proto::client::state::*;
use ureq_proto::client::*;
use ureq_proto::Error;

fn get() -> Request<()> {
    Request::get("http://a.test/x").body(()).unwrap()
}
fn post(k: &str, v: &str) -> Request<()> {
    Request::post("http://a.test/x").header(k, v).body(()).unwrap()
}
fn sent(req: Request<()>) -> SendRequestResult {
    let mut c = Call::new(req).unwrap().proceed();
    c.write(&mut [0; 4096]).unwrap();
    c.proceed().unwrap().unwrap()
}
fn waiting(req: Request<()>) -> Call<RecvResponse> {
    match sent(req) {
        SendRequestResult::RecvResponse(c) => c,
        _ => panic!("not waiting for the response"),
    }
}
fn sending(req: Request<()>) -> Call<SendBody> {
    match sent(req) {
        SendRequestResult::SendBody(c) => c,
        _ => panic!("not sending a body"),
    }
}
fn expecting() -> Call<Await100> {
    match sent(Request::post("http://a.test/x").header("expect", "100-continue").header("content-length", "2").body(()).unwrap()) {
        SendRequestResult::Await100(c) => c,
        _ => panic!("not awaiting 100"),
    }
}
// The call after a whole head.
fn answered(req: Request<()>, head: &str) -> RecvResponseResult {
    let mut c = waiting(req);
    let (n, r) = c.try_response(head.as_bytes(), false).unwrap();
    assert!(n == head.len() && r.is_some());
    c.proceed().unwrap()
}
fn reading(head: &str) -> Call<RecvBody> {
    match answered(get(), head) {
        RecvResponseResult::RecvBody(c) => c,
        _ => panic!("no body"),
    }
}
fn redirecting(req: Request<()>, head: &str) -> Call<Redirect> {
    match answered(req, head) {
        RecvResponseResult::Redirect(c) => c,
        RecvResponseResult::RecvBody(mut c) => {
            c.read(b"", &mut [0; 8]).unwrap();
            match c.proceed().unwrap() {
                RecvBodyResult::Redirect(c) => c,
                _ => panic!("no redirect"),
            }
        }
        _ => panic!("no redirect"),
    }
}
const CHUNKED: &str = "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n";

fn main() {
    // R1: a request refused before anything is written stays refused, and nothing is written
    for (req, want) in [
        (Request::post("http://a.test/").header("host", "a").header("host", "b").body(()).unwrap(), Error::TooManyHostHeaders),
        (Request::post("http://a.test/").header("content-length", "1").header("content-length", "1").body(()).unwrap(), Error::TooManyContentLengthHeaders),
        (post("content-length", "x"), Error::BadContentLengthHeader),
        (Request::post("http://a.test/").header("content-length", "1").header("transfer-encoding", "chunked").body(()).unwrap(), Error::ConflictingBodyHeaders),
        (Request::head("http://a.test/").header("content-length", "1").body(()).unwrap(), Error::BodyNotAllowed),
    ] {
        let mut c = Call::new(req).unwrap().proceed();
        let mut out = [7; 512];
        for _ in 0..2 {
            assert_eq!(c.write(&mut out).as_ref(), Err(&want));
            assert!(out == [7; 512] && !c.can_proceed());
        }
        assert!(c.proceed().unwrap().is_none());
    }
    let mut c = Call::new(Request::put("http://a.test/").version(Version::HTTP_10).method(Method::OPTIONS).body(()).unwrap()).unwrap().proceed();
    assert!(matches!(c.write(&mut [0; 512]), Err(Error::MethodVersionMismatch(..))));

    // R2: an output too small for the next line is an error that reports nothing written (the buffer may hold part of
    // the line); a retry with room goes on from there
    let mut c = Call::new(get()).unwrap().proceed();
    let (mut head, mut small, mut large) = (Vec::<u8>::new(), [7; 5], [0; 64]);
    assert_eq!(c.write(&mut small), Err(Error::OutputOverflow));
    let mut line = [0; 20];
    let n = c.write(&mut line).unwrap();
    head.extend(&line[..n]);
    assert!(!c.can_proceed());
    assert_eq!(c.write(&mut small), Err(Error::OutputOverflow));
    let n = c.write(&mut large).unwrap();
    head.extend(&large[..n]);
    assert_eq!(head, b"GET /x HTTP/1.1\r\nhost: a.test\r\n\r\n");
    assert!(c.can_proceed());
    assert_eq!(c.write(&mut large), Ok(0)); // called again: nothing twice

    // R3: awaiting 100: part of a head changes nothing, an interim response is taken, the timer may end the wait
    let mut c = expecting();
    assert_eq!(c.try_read_100(b"HTTP/1.1 10"), Ok(0));
    assert_eq!(c.try_read_100(b"HTTP/1.1 100 Continue\r\nX: y\r\n"), Ok(0));
    assert!(c.can_keep_await_100());
    assert_eq!(c.try_read_100(b"HTTP/1.1 103 Early Hints\r\n\r\n"), Ok(28));
    assert!(c.can_keep_await_100());
    assert_eq!(c.try_read_100(b"HTTP/1.1 100 Continue\r\n\r\nHTTP"), Ok(25));
    assert!(!c.can_keep_await_100());
    assert!(matches!(c.proceed(), Ok(Await100Result::SendBody(_))));
    assert!(matches!(expecting().proceed(), Ok(Await100Result::SendBody(_))));

    // R4: a final or unreadable answer ends the wait; the final one is left for the next state and the body is not sent
    let mut c = expecting();
    assert_eq!(c.try_read_100(b"HTTP/1.1 417 No\r\nConte"), Ok(0));
    assert!(!c.can_keep_await_100());
    let Ok(Await100Result::RecvResponse(mut c)) = c.proceed() else { panic!() };
    assert!(c.try_response(b"HTTP/1.1 417 No\r\nContent-Length: 0\r\n\r\n", false).unwrap().1.is_some());
    let Some(RecvResponseResult::Cleanup(c)) = c.proceed() else { panic!() };
    assert!(c.must_close_connection());
    let mut c = expecting();
    assert!(matches!(c.try_read_100(b"nonsense\r\n\r\n"), Err(Error::HttpParseFail(_))));
    assert!(!c.can_keep_await_100());
    assert!(matches!(c.proceed(), Ok(Await100Result::SendBody(_)))); // the error does not end the call

    // R5: body octets that are refused are not written and not counted
    let mut c = sending(post("content-length", "3"));
    let mut out = [7; 16];
    assert_eq!(c.write(b"1234", &mut out), Err(Error::BodyLargerThanContentLength));
    assert_eq!(c.consume_direct_write(4), Err(Error::BodyLargerThanContentLength));
    assert_eq!(out, [7; 16]);
    assert_eq!(c.write(b"123", &mut out[..2]), Ok((2, 2)));
    assert!(!c.can_proceed());
    assert_eq!(c.write(b"3", &mut out), Ok((1, 1)));
    assert!(c.can_proceed());
    assert_eq!(c.write(b"4", &mut out), Err(Error::BodyContentAfterFinish));
    let mut c = sending(post("transfer-encoding", "chunked"));
    assert_eq!(c.consume_direct_write(1), Err(Error::BodyIsChunked));
    assert_eq!(c.write(b"ab", &mut out), Ok((2, 7)));
    assert_eq!(&out[..7], b"2\r\nab\r\n");
    assert_eq!(c.write(b"", &mut out[..4]), Ok((0, 0))); // no room for the last chunk
    assert!(!c.can_proceed());
    assert_eq!(c.write(b"", &mut out), Ok((0, 5)));
    assert!(c.can_proceed());
    assert_eq!(c.write(b"c", &mut out), Err(Error::BodyContentAfterFinish));
    assert!(sending(post("content-length", "3")).proceed().is_none());

    // R6: part of a response head takes nothing; interim responses are dropped one at a time
    let mut c = waiting(get());
    let whole = b"HTTP/1.1 100 Continue\r\nA: b\r\n\r\nHTTP/1.1 204 None\r\n\r\n";
    for n in 0..31 {
        assert!(matches!(c.try_response(&whole[..n], false), Ok((0, None))));
    }
    assert!(!c.can_proceed());
    assert!(matches!(c.try_response(whole, false), Ok((31, None))));
    assert!(!c.can_proceed());
    assert!(matches!(c.try_response(&whole[31..], false), Ok((21, Some(_)))));
    assert!(waiting(get()).proceed().is_none());

    // R7: a head that cannot be read or framed gives no response and no way on
    for (head, want) in [
        ("HTTP/1.1 2x0 OK\r\n\r\n", Error::HttpParseFail(String::new())),
        ("HTTP/1.1 099 Low\r\n\r\n", Error::HttpParseFail(String::new())),
        ("HTTP/1.1 200 OK\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\n", Error::TooManyContentLengthHeaders),
        ("HTTP/1.1 200 OK\r\nContent-Length: -1\r\n\r\n", Error::BadContentLengthHeader),
        ("HTTP/1.1 200 OK\r\nContent-Length: 99999999999999999999\r\n\r\n", Error::BadContentLengthHeader),
    ] {
        let mut c = waiting(get());
        let e = c.try_response(head.as_bytes(), false).unwrap_err();
        assert_eq!(std::mem::discriminant(&e), std::mem::discriminant(&want), "{head}: {e}");
        assert!(!c.can_proceed() && c.proceed().is_none());
    }
    let many = format!("HTTP/1.1 200 OK\r\n{}\r\n", "A: b\r\n".repeat(200));
    assert!(matches!(waiting(get()).try_response(many.as_bytes(), false), Err(Error::HttpParseTooManyHeaders)));

    // R8: a cut head is accepted only on request, only for a redirect with a target, and closes the connection
    let cut = b"HTTP/1.1 302 Found\r\nLocation: /y\r\n";
    assert!(matches!(waiting(get()).try_response(cut, false), Ok((0, None))));
    for no in [&b"HTTP/1.1 200 OK\r\nLocation: /y\r\n"[..], b"HTTP/1.1 302 Found\r\nA: b\r\n", b"HTTP/1.1 302 Found\r\nLocation:\r\n", b"HTTP/1.1 30"] {
        assert!(matches!(waiting(get()).try_response(no, true), Ok((0, None))));
    }
    let mut c = waiting(get());
    assert!(matches!(c.try_response(cut, true), Ok((34, Some(_)))));
    let Some(RecvResponseResult::Redirect(c)) = c.proceed() else { panic!() };
    assert!(c.must_close_connection());

    // R9: a body in pieces: nothing without input or room, no way on before the end
    let mut c = reading("HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\n");
    let mut out = [0; 8];
    assert_eq!(c.read(b"", &mut out), Ok((0, 0)));
    assert_eq!(c.read(b"abc", &mut []), Ok((0, 0)));
    assert_eq!(c.read(b"abcd", &mut out[..2]), Ok((2, 2)));
    assert!(!c.can_proceed());
    assert_eq!(c.read(b"cd", &mut out), Ok((1, 1)));
    assert_eq!(c.read(b"d", &mut out), Ok((0, 0)));
    assert!(matches!(c.proceed(), Some(RecvBodyResult::Cleanup(c)) if !c.must_close_connection()));
    assert!(reading("HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\n").proceed().is_none());
    let mut c = reading("HTTP/1.1 200 OK\r\n\r\n");
    assert_eq!(c.read(b"ab", &mut out), Ok((2, 2)));
    assert!(matches!(c.proceed(), Some(RecvBodyResult::Cleanup(c)) if c.must_close_connection()));

    // R10: chunk syntax cut anywhere waits for more; every cut gives the same content
    let body = b"3;x=y\r\nabc\r\n0a\r\n0123456789\r\n0\r\nT: u\r\n\r\n";
    for at in 0..body.len() {
        let mut c = reading(CHUNKED);
        let (mut got, mut pos) = (Vec::new(), 0);
        for end in [at, body.len()] {
            loop {
                let (i, o) = c.read(&body[pos..end], &mut out).unwrap();
                pos += i;
                got.extend(&out[..o]);
                if i == 0 { break; }
            }
            assert_eq!(c.can_proceed(), end == body.len());
        }
        assert_eq!((pos, &got[..]), (body.len(), &b"abc0123456789"[..]), "cut at {at}");
    }

    // R11: broken chunk syntax is an error, and there is no way on
    for (body, want) in [
        (&b"zz\r\n"[..], Error::ChunkLenNotANumber),
        (b"\xff\r\n", Error::ChunkLenNotAscii),
        (b"123456789012345678901\r\n", Error::ChunkExpectedCrLf),
        (b"1\r\nab\r\n", Error::ChunkExpectedCrLf),
    ] {
        let mut c = reading(CHUNKED);
        assert_eq!(c.read(body, &mut out), Err(want));
        assert!(!c.can_proceed() && c.proceed().is_none());
    }

    // R12: a redirect that is not followed leaves the call and its verdict on the connection as they were
    let mut c = redirecting(get(), "HTTP/1.1 302 Found\r\nContent-Length: 0\r\n\r\n");
    assert!(matches!(c.as_new_call(RedirectAuthHeaders::Never), Err(Error::NoLocationHeader)));
    assert!(!c.must_close_connection() && !c.proceed().must_close_connection());
    let mut c = redirecting(get(), "HTTP/1.1 302 Found\r\nLocation: http://[\r\nContent-Length: 0\r\n\r\n");
    for _ in 0..2 {
        assert!(matches!(c.as_new_call(RedirectAuthHeaders::Never), Err(Error::BadLocationHeader(_))));
    }
    assert!(!c.must_close_connection());
    let gone = Request::delete("http://a.test/x").body(()).unwrap();
    let mut c = redirecting(gone, "HTTP/1.1 307 Again\r\nLocation: /y\r\nContent-Length: 0\r\n\r\n");
    for _ in 0..2 {
        assert!(matches!(c.as_new_call(RedirectAuthHeaders::Never), Ok(None)));
    }
    assert!(!c.must_close_connection());

    // F8: CONNECT with a URI that has no authority panics
    let request = Request::builder().method("CONNECT").uri("/x").body(()).unwrap();
    let mut c = Call::new(request).unwrap().proceed();
    std::panic::set_hook(Box::new(|_| {}));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| c.write(&mut [0; 512])));
    let _ = std::panic::take_hook();
    assert!(r.is_err(), "F8 is gone");
    println!("F8: CONNECT without an authority panics");
    println!("recovery paths R1 to R12 behave as recorded");
}
