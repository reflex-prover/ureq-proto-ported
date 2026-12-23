# ureq-proto: HTTP/1.1 client

- **Implementation:** ureq-proto, commit `057355afe496147a3132137199b001d640d132ce` (2026-12-19, after 0.7.2).
- **Component:** the client call `Call<State>` (`src/client/`), with `body.rs`, `chunk.rs`, `parser.rs`, `util.rs` and
  `ext.rs`. The `ureq` crate (sockets, connection pool, TLS) is the host, and so are the `http` and `httparse` crates.
- **Properties:** see [property-map.md](property-map.md).
- **Status:** done, no clause `not proved`. The specification has not been reviewed by a person.
- **Findings:** nine, all fixed in the port. F8 is described; the others have not been reported upstream, and their details
  are held back (see [HANDOFF.md](../../../HANDOFF.md)).
- **Results:** [verification-summary.md](verification-summary.md). How to rerun them: [gate.md](gate.md).
