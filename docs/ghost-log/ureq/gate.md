# ureq-proto: gate

Run from a reflex checkout with this repository mounted at `cases/ureq-proto-ported`. Each script exits 0 when it passes.

| Script | What it checks | Log in `evidence/` |
|---|---|---|
| `scripts/ureq/check.sh` | No forbidden attribute; ghost logs created only where `surface/ghost-sites.txt` says; the calls in `surface/top.txt` are made; Verus on the whole case; step contracts, StateMatch, ghost fields and I/O boundary; the trusted manifest is empty; `audit-surface.md` is current | `check.log` |
| `scripts/ureq/negative_controls.py --evidence FILE` | Each named wrong version is rejected with the error it names, and the alternative fix verifies | `negative-controls.txt` |
| `scripts/ureq/diff.sh` | The port and unmodified upstream agree on 200,000 random exchanges; httparse keeps the host contract; the composed client reaches each way to end | `diff.log` |
| `scripts/ureq/port_diff.sh` | Each function that differs from upstream carries a tag and has a row in `port-audit.md` | `port_diff.log` |
| `scripts/ureq/recovery.sh` | Upstream behaves on each recovery path as `recovery-paths.md` says | `recovery.log` |
| `scripts/ci_local.sh lint` (reflex) | Reflex's own lints, with this case mounted | `ci_lint.log` |

`diff.sh` leaves out inputs on which a fix makes the port differ.
