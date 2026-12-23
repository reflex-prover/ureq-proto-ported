#!/usr/bin/env bash
# Recovery-path witnesses on unmodified ureq-proto, independent of the Verus port.
set -euo pipefail
cd "$(dirname "$0")/../.."
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$PWD/scripts/ureq/target}
scripts/fetch_ureq.sh
cargo +1.100.1 run --locked --manifest-path scripts/ureq/Cargo.toml --bin recovery
