# ureq-proto: the specification

**Not reviewed by a person.**

The model is `src/protocol/Http1/`: one HTTP/1.1 exchange, seen from the client's end of a connection. It is new, written
from RFC 9112 and RFC 9110. The framing rules are stated for responses and for requests; this case proves the client
properties only.

| File | What it states | Source |
|---|---|---|
| `fields.rs` | Repeated lines as one list, list elements, Content-Length values | RFC 9110 §5.3, §5.6.1, §8.6 |
| `chunked.rs` | The chunked coding, read left to right, and a proof that it accepts exactly the grammar | RFC 9112 §7.1 |
| `framing.rs` | Where a message ends; whether the connection persists | RFC 9112 §6.1, §6.3, §9.3; RFC 9110 §9.3.6, §15.2 |
| `mod.rs` | The state, the actions and their guards | below |
| `safety.rs` | `theorem_safe`: the clauses hold in every state of every behavior | |

## Actions

| Action | Guard | Source |
|---|---|---|
| `Request`, `Write`, `Direct` | The head goes first, and the body only while the request is open, within the length or the coding the request declares | RFC 9112 §2.1, §6.3; RFC 9110 §8.6 |
| `Sent` | The octets sent are a complete body under the request's own framing | RFC 9112 §6.3 items 3 to 7 |
| `Refuse` | The request is not complete, and the octets at hand are a head, or a start of one with its status, that is no 1xx other than 101 | RFC 9110 §10.1.1, §15.2 |
| `Interim` | A complete head with a 1xx status other than 101 | RFC 9110 §15.2 |
| `Final` | A complete head with any other status, once the request is sent or refused, and the framing §6.3 gives it | RFC 9112 §6.3 |
| `Body` | The octets stay within the message | RFC 9112 §6.3, §7.1 |
| `Over(reuse)` | The message is complete or close-delimited; reuse only if §9.3 lets the connection persist and both messages are complete | RFC 9112 §9.3, §9.6 |
| `Force` | Before the final response | `source: code` (`force_recv_body`) |
| `Cut` | The request is sent or refused, and no complete head is in the octets, which name a 3xx with a non-empty Location | `source: code` (`allow_partial_redirect`) |

## Choices

- **Transfer-Encoding in HTTP/1.0.** §6.1 says to treat the framing as faulty "even if a Content-Length is present". The
  model reads such a body to the close of the connection and never lets the connection persist.
- **Whitespace around chunk-size.** The grammar allows it only before an extension. The model removes SP and HTAB on both
  sides, as RFC 9110 §2.4 and §5.6.3 let a recipient do. Any other octet that is not a hex digit makes the body invalid.
- **An HTTP/1.0 request.** §9.3 is read by both ends. The server closes after answering a 1.0 request without
  `keep-alive`, so such an exchange does not leave the connection reusable, whatever the response says.
- **`close` in a 1xx.** §9.3 reads the options of "the most recently received message", so only the final response counts.

## Assumptions and omissions

- **The grammar of a response head is a constant of the model** (`Grammar`). `httparse` and `http` parse heads in the
  code. The claim says nothing about how octets become a status line and fields.
- **Transfer codings other than chunked are not decoded.** After `gzip, chunked` the content is the gzip octets, as in
  the code.
- **Trailer fields and chunk extensions are skipped, and their syntax is not checked.** Neither does the code.
- **Errors are always allowed.** The model says what the caller is given, not that a valid message is accepted. The code
  rejects a chunk-size line over 20 octets, and a response with an invalid Content-Length beside Transfer-Encoding.
- **No liveness.** A chunk-size line with a bare CR makes the code wait forever; the model allows that.
- **The request head's octets are not modeled**, only its method, version and lines. Which lines the client adds, and their
  values, are part of the theorem (`added`); that the octets written are these lines is compared by `diff.sh` only.
- **One exchange.** Pipelining is not modeled, and ureq-proto does not offer it.
- **Redirects are not modeled**: the new call starts a new exchange. The theorem says how its request follows from the
  last one (`redirected`), and the contract of `as_new_call` gives its method,
  its version, and its lines: the old ones in order, without Content-Length, Transfer-Encoding and Cookie, and with
  Authorization only for a trusted target. The target is what the host makes of the last Location line.
- **Errors are not observed.** A port that reports a malformed body as nothing read yet, or closes a connection it could
  keep, satisfies the clauses.
- **Which reason `close_reason()` names, and where `read` stops when asked to stop at chunks,** are compared by `diff.sh`
  only.
