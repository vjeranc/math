#!/usr/bin/env bash
# Check the main library, then optionally the independent forest project.
set -euo pipefail
cd "$(dirname "$0")"
if (( $# > 1 )) || [[ $# -eq 1 && $1 != --with-forest ]]; then
    echo "Usage: ./check.sh [--with-forest]" >&2
    exit 2
fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
ulimit -s 262144
ensure_mathlib() {
    if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
        lake exe cache get
    fi
}
ensure_mathlib
./scripts/schanuel.sh
lake build Math
lake env lean scripts/Audit.lean

if [[ ${1:-} == --with-forest ]]; then
    (
        cd fixed-rtrt
        ensure_mathlib
        lake build
    )
fi
