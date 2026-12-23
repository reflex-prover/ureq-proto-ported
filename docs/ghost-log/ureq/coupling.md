# ureq-proto: coupling

Each call holds a ghost journal ([coupling.rs](../../../src/ports/ureq/coupling.rs)): the log, what was taken from the
server, and what was handed out. Every action is one closed segment of the log: its trigger, one `Set` of the whole
state, its message if it has one, and the close.

| Obligation | Where it stands |
|---|---|
| StateMatch | `Inner::state_match` in [client/mod.rs](../../../src/ports/ureq/client/mod.rs). The code forgets octets once they have crossed, so 13 of the 14 fields are the log's; the comment there says how the code stands to each |
| IOMatch | `Journal::io_ok`: the records of what crossed are what the log says was taken and sent. The five functions of `Journal` that extend them are called where the buffers are read or written, with those octets |
| LogLegal | `Journal::inv`, kept by `record`: an action needs its guard `can` in the state before it |
| Growth | Every step says it recorded one named action (`did`) or none (`kept`) |
| Composition | `conclude` in [exec_bridge.rs](../../../src/ports/ureq/exec_bridge.rs): `theorem_log_refines`, then `theorem_safe` on the last state |

## The states

| Type | Invariant | Says |
|---|---|---|
| `Prepare` | `prepared` | Nothing has happened |
| `SendRequest` | `sending` | The head is being written; recorded once its last line is out |
| `Await100` | `awaiting` | No final response; the body is untouched, or given up |
| `SendBody` | `sending_body` | The writer stands where the octets sent leave the declared body |
| `RecvResponse` | `receiving` | The request is complete or given up; a reader is set exactly if there is a response |
| `RecvBody` | `reading` | The reader stands where the octets taken leave the body |
| `Redirect`, `Cleanup` | `over` | The recorded verdict is `!must_close_connection()` |

The invariant that carries clauses 3 and 4 is the last line of `reads`: if no reason to close was found, the request is
complete and section 9.3 lets the connection persist.

## Not recorded

- The octets of the request head. `asks` ties the recorded request to the caller's, and `diff.sh` compares the octets.
- Octets of a body in which `read` failed. The call returns an error and reports nothing used.
