# ureq-proto: host contract

[theorem_exec_ureq](../../../src/ports/ureq/exec_bridge.rs) takes any request, any octets from the server, any split of
them into pieces, and any sequence of calls the caller makes (`Op`). What it leaves to others:

| Provider | Contract | Checked by |
|---|---|---|
| The server | Nothing | |
| httparse (`HeadParser`) | `parse` is a function of the octets. A complete head is complete on its own, whatever follows it, and no part of an incomplete one is complete. A partial result has read at least the version and the code when it gives them | `scripts/ureq/diff.sh`, on 200,000 heads |
| The caller's request | Every Transfer-Encoding line it sets ends in `chunked` (`line_ok`). ureq sets only `chunked`. A name ureq has a constant for is held as that constant (`well_named`), which `HeaderName::from_bytes` ensures | premise of the theorem |
| The caller's calls | `try_read_100` only while `can_keep_await_100()`; `try_response` and `force_recv_body` only before there is a response; no call but `drop` after `RecvBody::read` failed; no second `as_new_call` after one that gave a call, because the first takes the request | the driver keeps to it |
| The caller's buffers | The octets offered to a call start where the last one stopped: it drops exactly what was reported used | the driver keeps to it |
| The pool | A connection goes back only if `must_close_connection()` is false, once the call is over. A call that is dropped earlier closes its connection | |
| `join` | Returns some URI or an error for a redirect target, and does not panic. Nothing is assumed of the result; the new call's target is that result | premise of the theorem |
| `http` | A `Uri`'s parts are what its accessors return; `HeaderName` and `HeaderValue` keep the octets | `diff.sh`, through the conversions |
| Allocation | Succeeds | |

`Table` in [published.rs](../../../src/ports/ureq/published.rs) is a parser that knows any heads and any starts of heads,
says of each whatever it is told, and may fail. It keeps the contract, so the contract can be met, and promises
nothing of which octets are a head, what one says, how two compare, or whether a parse succeeds.

Outside `can_proceed()`, `proceed` returns `None` and drops the call. The driver keeps the call instead, as ureq does.

Not ported: the server half of the crate, `headers_map`, `HeaderCasing`, `Debug`, logging, and the texts of errors and
close reasons.
