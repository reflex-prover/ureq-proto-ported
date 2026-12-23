# Sourced by the case scripts. This repository is a submodule of reflex
# (https://github.com/reflex-prover/reflex) at cases/ureq-proto-ported; the ReFlex
# framework and its review tools come from that checkout. Sets CASE (this
# repository), REFLEX (the reflex checkout) and CASE_REL (CASE relative to REFLEX).
CASE=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
REFLEX=${REFLEX_ROOT:-$(git -C "$CASE" rev-parse --show-superproject-working-tree)}
if [[ -z $REFLEX || ! -f $REFLEX/src/protocol/ghost_log_core.rs ]]; then
    echo "Run inside a reflex checkout: git clone --recurse-submodules https://github.com/reflex-prover/reflex" >&2
    exit 2
fi
REFLEX=$(cd "$REFLEX" && pwd)
CASE_REL=$(realpath --relative-to="$REFLEX" "$CASE")
if [[ $CASE_REL != cases/ureq-proto-ported ]]; then
    echo "Expected this repository at cases/ureq-proto-ported in reflex, found $CASE_REL" >&2
    exit 2
fi
# What a run checked: the commit, and a hash of the files that differ from it, untracked included.
state() {
    local dir=$1 dirty
    dirty=$(git -C "$dir" status --porcelain --untracked-files=all --ignore-submodules=all | cut -c4- | LC_ALL=C sort)
    if [[ -z $dirty ]]; then
        git -C "$dir" rev-parse HEAD
    else
        echo "$(git -C "$dir" rev-parse HEAD) plus $(wc -l <<<"$dirty") changed files, content $(cd "$dir" && xargs -d '\n' cat -- <<<"$dirty" 2>/dev/null | sha256sum | cut -c1-16)"
    fi
}
