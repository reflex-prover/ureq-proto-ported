# ureq-proto: verification results

[theorem_exec_ureq](../../../src/ports/ureq/exec_bridge.rs) is an executable Verus theorem. It runs the ported client
through a chain of exchanges, for any request, any octets from the server, any split of them into pieces, and any
sequence of the caller's calls. After each exchange it ensures `result`:

- the log is a behavior of the [HTTP/1.1 model](spec.md), so every guard held when its action was taken;
- the octets the client reported used are the interim heads, the final head and the body, in that order;
- the caller's content is the body's content under the framing of RFC 9112 section 6.3;
- `must_close_connection()` is false only if the connection persists, both messages are complete, and the response was
  neither read to the close, nor a 101, nor the opening of a tunnel.

An exchange that stops early, on an error or because the caller stops, is covered up to that point. It gives no verdict.

## What makes the statement mean what it says

- `views_fixed`, `heads_fixed` and `records_fixed` restate each view the theorem is written with.
- `agrees` compares the model's state with what the driver collected from return values, not with the port's fields.
- The driver calls `must_close_connection()` itself; `close_reason` is not trusted to agree with it.
- [published.rs](../../../src/ports/ureq/published.rs) states each public function's contract a second time and calls it, so
  a contract cannot be weakened, nor its precondition strengthened, in the client alone.
- `Host`, in the same file, states what is asked of the parser a second time. `HeadParser` is shown to ask no more and no
  less.
- `Outcome` also records what the caller asked for: a forced body, a head cut short, and what it offered while awaiting a
  100. `agrees` ties the model's `forced`, `cut` and `refusal` to it.

## What it does not say

- That a valid response is accepted, or that a call ends. Errors are allowed everywhere.
- That the request head's octets are the lines the theorem speaks of, or where a redirect goes. `diff.sh` compares these with upstream.
- How octets become a status line and fields. That is httparse's work, under the [host contract](host-contract.md).

## Results

Run on 2026-12-23 with Verus 0.2026.12.20.7c69201. The logs are in [evidence/](evidence/). `check.sh`, `diff.sh`, `port_diff.sh` and
`recovery.sh` ran on the code of this repository's first commit. The controls, public and private, ran just before the last change to
that code, which split one proof in [chunked.rs](../../../src/protocol/Http1/chunked.rs) to make it cheaper and changed no statement. A
rerun of the controls is under way.

- `check.sh`: 621 verified, 0 errors; no trusted items.
- `negative_controls.py`: 156 wrong versions rejected, each with the error it names, and one alternative fix accepted.
- Private controls, for the undisclosed findings: 9 rejected and 8 alternative fixes accepted. Their log is not in this
  repository.
- `diff.sh`: the port and upstream agree on 200,000 random exchanges.
- `port_diff.sh`: 62 functions as upstream, 57 changed, 38 only in the port and 76 not ported; each change is tagged and audited.
- `recovery.sh` and reflex's `ci_local.sh lint`: passed.
