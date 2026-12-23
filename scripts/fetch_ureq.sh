#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../third_party"
url=$(sed -n 's/^url=//p' ureq.lock)
commit=$(sed -n 's/^commit=//p' ureq.lock)
if [[ ! -d ureq/.git ]]; then
    git init -q ureq
fi
if [[ $(git -C ureq rev-parse -q --verify HEAD || true) != "$commit" ]]; then
    git -C ureq fetch -q --depth 1 "$url" "$commit"
    git -C ureq checkout -q --detach FETCH_HEAD
fi
[[ $(git -C ureq rev-parse HEAD) == "$commit" ]] || { echo "Wrong upstream commit" >&2; exit 1; }
git -C ureq diff --quiet HEAD -- || { echo "Modified upstream tree" >&2; exit 1; }
echo "ureq-proto @ $commit"
