Findings F1 to F7 and F9 have not been reported upstream. They appear as `F<n>: undisclosed`: this repository does not describe
them or carry their witnesses and controls. The port's fixes, and the inputs `diff.sh` leaves out, do show where they are.

# ureq-proto: handoff

The specification has not been reviewed by a person.

## Claim

Verus accepts the port and rejects these 165 named controls, under the [host contract](docs/ghost-log/ureq/host-contract.md).

The port is the client side of ureq-proto at `057355af`. For any request, any octets from the server, any split of them
and any sequence of the caller's calls, the four clauses of the
[property map](docs/ghost-log/ureq/property-map.md) hold. None is marked `not proved`.

- **Shape:** several nodes no, interleaving no, restart no.
- **`source: code` clauses:** `Force` (`force_recv_body`) and `Cut` (`allow_partial_redirect`). Both happen only when the
  caller asks.
- **Fixes in the port:** F1 to F9 ([findings](docs/ghost-log/ureq/findings.md)). Upstream as it stands does not satisfy
  the clauses.
- **Trusted items:** none.

## Assumptions and omissions

Those of [spec.md](docs/ghost-log/ureq/spec.md#assumptions-and-omissions). The ones most likely to surprise:

- Errors and needless closes are always allowed. Nothing says a valid response is accepted.
- The octets of the request head are not specified, only its method, version and lines. `diff.sh` compares them with
  upstream.
- How octets become a status line and fields is httparse's work.
- Each Transfer-Encoding line the caller sets must end in `chunked`.
- The theorem is about the calls its driver makes. `published.rs` states each function's contract for any caller.

## Controls

165 in all: 156 in `scripts/ureq/negative_controls.py`, and the rest private, because they show what the undisclosed
findings are. Each fix has upstream's code put back, which is rejected, and another fix, which verifies.

## How far the specification was tested

Four rounds of a review wrote wrong ports to find what the claim does not catch, and each round found gaps. In the
fourth, 19 of 21 wrong ports still verified, and six of them broke a clause. All known gaps are closed
([spec changes](docs/ghost-log/ureq/spec-changes.md)), but the rules allow no fifth round, so nobody has attacked the
final version. Treat the statement as the first thing to review: `result` in `exec_bridge.rs`, then `published.rs`.

## Decisions a reviewer may want to change

- A body with Transfer-Encoding in an HTTP/1.0 response is read to the close of the connection.
- SP and HTAB around a chunk-size are accepted.
- After an HTTP/1.0 request without `keep-alive` the connection is not reusable, whatever the response says.
- F1 to F7 and F9 are treated as security-relevant. Upstream has no `SECURITY.md`, and none was checked to be public.

## Not applicable from the control list

Nothing is stored and no effect is owed, so there is no control for a send before a durable write, a resume past a
durable prefix, or an effect redeemed twice.

## License files

`src/ports/ureq/LICENSE-APACHE.txt` and `LICENSE-MIT.txt`, copied from upstream.
