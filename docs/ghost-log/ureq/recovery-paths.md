# ureq-proto: recovery paths

Every error, retry, partial-input and undecodable-input path of the client at 057355af (also upstream's head on
2026-12-22), in groups. `scripts/ureq/recovery.sh` runs each group on unmodified upstream and states the behavior.
Paths that belong to an undisclosed finding are not listed.

| Group | Paths (`src/`) | Behavior on upstream | In the port |
|---|---|---|---|
| R1 request refused | client/sendreq.rs:43, 127; client/amended.rs:217, 222, 227, 232, 238, 247, 255 | An error on every call; nothing is written, and the call cannot go on | Same; no action is recorded |
| R2 output too small for the head | client/sendreq.rs:208, 252-256 | `OutputOverflow` if not even one line fits; a later call goes on at the next line, and a call after the end writes nothing | Same; the request is recorded once, when its last line is out |
| R3 still awaiting 100 | client/await100.rs:50 (`Ok(None)`); parser.rs:38, 108, 115 | A partial interim head changes nothing; 1xx heads are taken; the caller's timer ends the wait at any time | Same |
| R4 the wait ends without 100 | client/await100.rs:52, and its arms for 101 and final statuses | A final status is left unread, the body is given up and the connection will close; an unreadable head is an error, after which the body may still be sent | Same |
| R5 body octets refused | client/sendbody.rs:28, 33, 54, 57, 99; body.rs:235-238 | An error, or `(0, 0)` when a chunk does not fit; nothing counts as sent | Same |
| R6 part of a response head | client/recvresp.rs:36, 109, 186; parser.rs:38 | Nothing is taken; interim heads are dropped one per call | Same |
| R7 head refused | client/recvresp.rs:31, 159; parser.rs:29, 47, 61; body.rs:373, 561, 564, 584, 592 | An error; there is no response and the call cannot go on | Same |
| R8 cut head | client/recvresp.rs:109, 119, 126; parser.rs:96, 132 | Accepted only if the caller asks, for a redirect with a target; no body is read and the connection will close | Same |
| R9 body in pieces | client/recvbody.rs:18, 93; body.rs:405 | `(0, 0)` without input or room; the call goes on only at the end of the body, or at any time if the close ends it | Same |
| R10 chunk syntax cut anywhere | chunk.rs:75, 129, 144, 162; util.rs:6, 7 | Waits; the content does not depend on where the input was cut | Same |
| R11 broken chunk syntax | body.rs:446; chunk.rs:81, 88, 90, 135 | An error, and the call cannot go on. Reading on after it is outside the caller's contract ([host-contract.md](host-contract.md)) | Same |
| R12 redirect not followed | client/redirect.rs:28, 32, 35, 49, 55, 58, 71; client/amended.rs:279, 287, 290, 308 | `None` or an error; the call and its verdict on the connection stay as they were | Same; the target comes from the host's `join` |

Two error paths cannot be reached: client/amended.rs:131 and 134 convert names and values that are already converted.
client/redirect.rs:99 cannot fail, since `Call::new` always succeeds.
