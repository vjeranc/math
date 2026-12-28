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
for dir in Proofs/*/; do
    for file in Statement.lean Proof.lean README.md; do
        [[ -s "$dir$file" ]] || { echo "Missing $dir$file" >&2; exit 1; }
    done
    topic=$(basename "$dir")
    grep -Fxq "import Proofs.$topic.Proof" Proofs.lean || {
        echo "Missing import for $topic in Proofs.lean" >&2
        exit 1
    }
done
ensure_mathlib
./scripts/schanuel.sh
lake build Math Proofs
lake env lean scripts/Audit.lean

if [[ ${1:-} == --with-forest ]]; then
    (
        cd OpenProblems/FixedRTRT
        ensure_mathlib
        lake build
    )
fi
