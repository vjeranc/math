#!/usr/bin/env bash
# Check all three libraries. The old --with-forest flag remains accepted.
set -euo pipefail
cd "$(dirname "$0")"
if (( $# > 1 )) || [[ $# -eq 1 && $1 != --with-forest && $1 != --smoke ]]; then
    echo "Usage: ./check.sh [--with-forest | --smoke]" >&2
    exit 2
fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
ulimit -s 262144
ensure_mathlib() {
    if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
        lake exe cache get
    fi
}
for dir in Proofs/*/ OpenProblems/*/; do
    group=${dir%%/*}
    for file in Statement.lean Proof.lean README.md; do
        [[ -s "$dir$file" ]] || { echo "Missing $dir$file" >&2; exit 1; }
    done
    topic=$(basename "$dir")
    grep -Fxq "import $group.$topic.Proof" "$group.lean" || {
        echo "Missing import for $topic in $group.lean" >&2
        exit 1
    }
done

if [[ ${1:-} == --smoke ]]; then
    # Keep the shared VPS on the small Mathlib dependency graph.
    lake exe cache get Mathlib.Algebra.Group.Hom.Defs Mathlib.Algebra.Group.Nat.Defs \
        Mathlib.Data.Nat.Basic Mathlib.Order.Bounds.Basic Mathlib.Tactic.Eval
    lake build Math.Shared.Graded Math.Shared.Minima Math.Shared.CollatzStaircase.Construction
    lake env lean scripts/Smoke.lean
    exit 0
fi

ensure_mathlib
./Exports/Schanuel/prepare.sh
lake build Math Proofs OpenProblems
lake env lean scripts/Audit.lean
lake env lean Exports/Usage.lean
