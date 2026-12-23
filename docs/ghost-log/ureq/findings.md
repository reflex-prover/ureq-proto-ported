# ureq-proto: findings

Nine bugs, each reproduced on unmodified upstream and fixed in the port. Eight are marked `undisclosed`: they may matter
for security and have not been reported upstream, so their triggers are held back.

Seen at 057355af, which is also upstream's head on 2026-12-22.

F1: undisclosed

F2: undisclosed

F3: undisclosed

F4: undisclosed

F5: undisclosed

F6: undisclosed

F7: undisclosed

F9: undisclosed

## F8: CONNECT without an authority panics

`Call::new` takes any `http::Request`. For CONNECT, the request target is the authority of the URI
(client/amended.rs:91), taken with `unwrap`. A request with the method CONNECT and the URI `/x` panics in the first
`write`. The caller chooses both, so a server cannot cause it. The port returns `BadHostHeader` instead, before anything
is written. Witness: `scripts/ureq/recovery.sh`.
