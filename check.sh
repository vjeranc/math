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

require_file() {
    [[ -f "$1" && -s "$1" ]] || { echo "Missing or empty $1" >&2; exit 1; }
}

# A group has a sibling index. Stop at results, which may have private subdirectories.
check_index() {
    local root=$1 dir module
    local -a expected=()
    require_file "$root.lean"
    for dir in "$root"/*/; do
        dir=${dir%/}
        require_file "$dir/README.md"
        module=${dir//\//.}
        if [[ -f "$dir.lean" ]]; then
            check_index "$dir"
        else
            require_file "$dir/Statement.lean"
            require_file "$dir/Proof.lean"
            module+=.Proof
        fi
        expected+=("import $module")
    done
    # Compare both ways so a deleted directory cannot leave a stale import.
    diff -u --label "Directories under $root" --label "$root.lean" \
        <(printf '%s\n' "${expected[@]}" | sort) \
        <(grep -E '^import (Proofs|OpenProblems)\.' "$root.lean" | sort)
}
check_index Proofs
check_index OpenProblems

if [[ ${1:-} == --smoke ]]; then
    # Keep the shared VPS on the small Mathlib dependency graph.
    lake exe cache get Mathlib.Algebra.Group.Hom.Defs Mathlib.Algebra.Group.Nat.Defs \
        Mathlib.Data.Nat.Basic Mathlib.Order.Bounds.Basic Mathlib.Tactic.Eval
    lake build Math.Shared.Graded Math.Shared.Minima Math.Shared.FiniteChecks \
        Math.Shared.CollatzStaircase.Construction
    lake env lean scripts/Smoke.lean
    exit 0
fi

ensure_mathlib
./Exports/Schanuel/prepare.sh
lake build Math Proofs OpenProblems
lake env lean scripts/Audit.lean
lake env lean Exports/Usage.lean
