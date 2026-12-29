# Which ordered forests are fixed by RTRT?

**Open.** The proposed classification holds **if and only if** the A-orbit returns to mirror symmetry exactly at indices 0, 1, 2 and 4. Lean checks the equivalence in [Proof.lean](Proof.lean). Excluding every later return remains open.

[Statement.lean](Statement.lean) gives two formulations, `Statement` for all forests and `ReturnTimes` for the orbit. Both use the [shared forest library](../../Math/Forests/README.md).

## The forest equation

Write `S(a)` for a tree with child forest `a`. Conjugation `R` reverses sibling order at every level. Transpose `T` fixes the empty forest and takes `S(a) b` to `S(T(b)) T(a)`. Both are involutions. The question in [Knuth’s *The Art of Computer Programming*, §7.2.1.6, exercise 17](Notes.md#knuths-exercises), asks when `R(T(f)) = T(R(f))`, equivalently `RTRT(f) = f`.

[Donaghey’s reduction](../../Math/Forests/Prim.lean) contracts unary nesting and removes interior leaf siblings. It commutes with both operations. The proposed list of [primitive representatives](../../Math/Forests/Fixed.lean) has eight entries. Lean packages each forest under an auxiliary root, excluded from its size.

| Forest nodes | Representatives |
|---|---|
| 0 | Empty forest |
| 1 | One leaf |
| 2 | Two leaves and their transpose |
| 5 | `orbit5a` and `orbit5b` |
| 14 | `orbit14a` and `orbit14b` |

For arbitrary forests, a [lift](../../Math/Forests/Lifts.lean) must reduce to its representative, and both the forest and its transpose must be [mirror symmetric](../../Math/Forests/Mirror.lean). A mirror forest is empty, has one central tree with mirror-symmetric children, or has a tree and its reflection surrounding a mirror forest. The extra conditions matter. Inserting a leaf on one side of the five-node example preserves its reduction and breaks symmetry, as `asymmetric_expansion` proves.

The open issue is whether the list is exhaustive. Testing a given forest for fixedness already works unconditionally.

## Why the A-orbit decides completeness

Start from the empty forest and append one leaf after each step.

```math
A_0 = [], \qquad A_{n+1}= R(T(A_n)) \,\mathbin{+\!+}\, [\mathrm{leaf}].
```

Here $\mathbin{+\negthinspace+}$ concatenates forests.

A return at index `k` means `R(A(k)) = A(k)`. The [orbit lemmas](../../Math/Forests/AOrbit.lean) rule out consecutive returns starting at index 2. They still allow an isolated return at or after 5.

1. [Descent](../../Math/Forests/Descent.lean) recovers a return from every nontrivial primitive solution after orienting it and removing its two outer leaves. Each recursive step strictly reduces the core’s node count.
2. [Returns.lean](Returns.lean) reverses those steps. Every return at `k ≥ 2` constructs a primitive fixed forest with exactly $\frac{k(k+3)}{2}$ nodes. Indices 2 and 4 give sizes 5 and 14. A return at `k ≥ 5` would produce at least 20 nodes and therefore a new representative.
3. [Classification.lean](Classification.lean) proves `generated_iff`. Starting with the empty forest, one leaf, two leaves and the forests constructed from actual returns, include their transposes. These are exactly the primitive solutions.
4. [Proof.lean](Proof.lean) extends this description to all forests in `by_returns` and proves the precise range of their reductions in `primitive_range`. The theorem `statement_iff_returnTimes` identifies the remaining conjecture. The final theorem `proof` takes the missing no-return bound as an explicit hypothesis.

## Check the reduction

From the repository root with the Mathlib cache installed, run

```sh
lake build OpenProblems.FixedRTRT.Proof
```

This target requires no Schanuel export. The root [check script](../../check.sh) also includes it in the axiom audit and counts it separately from completed results.

The [research notes](Notes.md) retain the original motivation, references and computational context. The [gallery](docs/primitive-rt-gallery.html) and [enumeration programs](scripts/) are independent of the Lean proof. To inspect the 14-node pair, run these commands in this directory.

```sh
make primitive_rtrt_cpu
./primitive_rtrt_cpu --n 14 --print-orbits
```

The original fixed-rtrt history is preserved through commit `411be8c`. These sources and the shared forest modules retain the [GPL-3.0-only license](LICENSE).
