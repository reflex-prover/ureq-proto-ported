#!/usr/bin/env bash
# Every function of the port is upstream's token for token, or tagged and listed in port-audit.md.
set -euo pipefail
source "$(dirname "$0")/reflex.sh"
cd "$CASE"
scripts/fetch_ureq.sh
python3 -I scripts/ureq/port_diff.py third_party/ureq/src
