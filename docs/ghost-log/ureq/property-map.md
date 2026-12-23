# ureq-proto: property map

**Shape.** Several nodes: no (one client; the server's octets are arbitrary). Interleaving: no (each call finishes its
effects before it returns). Restart: no (nothing is stored; a call lives in memory, and a new one starts from nothing).

Each clause is a conjunct of `result` in [exec_bridge.rs](../../../src/ports/ureq/exec_bridge.rs), which
`theorem_exec_ureq` ensures for every exchange of every run. It compares what the caller has with the octets of the
server's stream. `redirected` ties each request of a chain to the one before.

| # | Clause (the row's Property) | Model (`safety.rs`) | Conjunct for the port | Where the code is judged |
|---:|---|---|---|---|
| 1a | Body bytes handed to the caller are exactly the current response's body under RFC 9112 §6.3 framing | `exact`: `body == content_of(framing, raw)`, `framed(..)` | `content_is_exact`: `o.content@ == content_of(..)`, `framed(..)` | `BodyReader::for_response`, `BodyReader::read`, `RecvBody::read` |
| 1b | in order and within message boundaries | `exact`: `taken == interims + head + raw`, `within(framing, raw)` | `content_is_exact`: `stream.take(o.used) == ..`, `within(..)` | `Journal::give_response`, `Journal::give_body` |
| 2 | a 1xx is never final | `interims_dropped`, guards of `Over` and `Refuse` | `interims_are_not_final`: never the response, and never a reason to give up the request | `try_response`, `try_read_100` |
| 3 | a connection is reported reusable only when framing and Connection tokens allow it | `reported_rightly`: `reusable` | `reuse_is_right`: `persists`, `request_complete`, `complete` | `Inner::reads`, `can_end` |
| 4 | upgraded/close-delimited connections never return to the pool | `reported_rightly`: last three conjuncts | `reuse_is_right`: not `UntilClose`, status not 101, not `tunnel` | `RecvResponse::try_response`, `RecvResponse::proceed` |

101 is the one 1xx that is given to the caller as the response: it ends HTTP/1.1 on the connection (RFC 9110 §15.2.2).

The contract of each public function is stated again in [published.rs](../../../src/ports/ureq/published.rs), so it holds
for any caller, not only for the driver of the theorem. The lemmas at its end fix the meaning of the helpers those
contracts use.

`source: code` clauses: `Force` (a body the caller asks for against the rules) and `Cut` (a redirect whose head never
ends). Clause 1a holds for a forced body with the framing its fields declare, and a cut head has no body.

Every clause is proved. None is marked `not proved`.
