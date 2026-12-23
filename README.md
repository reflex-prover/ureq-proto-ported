# ureq-proto, ported for ReFlex

The ureq-proto case of [ReFlex](https://github.com/reflex-prover/reflex). It has three parts:
- a Verus port of the HTTP/1.1 client state machine of
  [ureq-proto at 057355af](https://github.com/algesten/ureq-proto/tree/057355afe496147a3132137199b001d640d132ce/src);
- the specification it is proved against, an HTTP/1.1 message-framing model taken from RFC 9112;
- the proofs, scripts and evidence.

**What is verified.** For any request, any octets from the server, any split of them and any sequence of the caller's calls:
- the body given to the caller is exactly the current response's body under RFC 9112 section 6.3, in order;
- a 1xx is never the final response, except 101, which ends HTTP/1.1 on the connection;
- a connection is reported reusable only when framing and the `Connection` options allow it;
- an upgraded or close-delimited connection is never reusable.

Verus accepts the port and rejects the 165 named wrong versions, under the
[host contract](docs/ghost-log/ureq/host-contract.md). The port carries nine fixes, so this is a claim about the corrected
port, not about upstream as it stands. Errors are always allowed: nothing says that a valid response is accepted. The
specification has not been reviewed by a person. [HANDOFF.md](HANDOFF.md) has the claim in full, with its assumptions and
omissions.

Start with the [case documentation](docs/ghost-log/ureq/README.md).

| Path | What it is |
|---|---|
| `src/ports/ureq/` | The port: code adapted from ureq-proto, plus its proof glue |
| `src/protocol/Http1/` | The specification and its safety proofs |
| `src/ureq_harness.rs` | The crate root for checking this case on its own |
| `scripts/ureq/` | Checks, differential test, port diff, negative controls, recovery witnesses |
| `third_party/ureq.lock` | The pinned upstream commit, fetched by `scripts/fetch_ureq.sh` |
| `docs/ghost-log/ureq/` | Specification, port ledger, host contracts, findings, results |

## Verify

This repository is a submodule of reflex at `cases/ureq-proto-ported`. The proofs use ReFlex's framework
(`src/protocol/ghost_log_*.rs`) and its review tools from the reflex checkout around them, so run
everything from there. Use the latest stable Verus, installed as reflex's
[`docs/quickstart.md`](https://github.com/reflex-prover/reflex/blob/main/docs/quickstart.md) describes.

```bash
git clone --recurse-submodules https://github.com/reflex-prover/reflex
cd reflex
export VERUS_BIN=/path/to/verus
cases/ureq-proto-ported/scripts/ureq/check.sh
cases/ureq-proto-ported/scripts/ureq/diff.sh
cases/ureq-proto-ported/scripts/ureq/port_diff.sh
python3 cases/ureq-proto-ported/scripts/ureq/negative_controls.py
```

Reflex's crate and CI do not include this case, so these scripts are its only checks. `check.sh` also runs
reflex's ghost-field and I/O-boundary lints on it.

## Licenses

ReFlex's code is under the [MIT license](LICENSE). The files under `src/ports/ureq/` are adapted from
ureq-proto and stay under its licenses, MIT or Apache-2.0
([`LICENSE-MIT.txt`](src/ports/ureq/LICENSE-MIT.txt), [`LICENSE-APACHE.txt`](src/ports/ureq/LICENSE-APACHE.txt)).
