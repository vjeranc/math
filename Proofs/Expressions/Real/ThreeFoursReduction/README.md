# When can three fours express a given positive integer?

For every positive integer `n`, the proof gives a necessary and sufficient condition for writing `n` with exactly three fours. It allows arbitrary real intermediate values in the [original grammar](../../../../Math/Shared/RealFours.lean) and any finite number of square roots.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Definitions](../../../../Math/ThreeFours/NormalForms.lean)

This project generalizes the [proof for 91](../MinimumFor91/README.md) to a variable target in the same [historical puzzle](../../../../Math/ThreeFours/History.md).

## What the reduction proves

- **Two fours.** For a rational number `q`, `ThreeFours.rational_projection_iff_two_fours` characterizes representability by a rational projection. A factorial or derangement step keeps its input witness, so the proof can reconstruct an expression in the reverse direction.
- **Three fours.** In `ThreeFours.writes_three_iff_normal_form`, removing outer signs and square roots leaves a magnitude $n^{2^k}$ for some `k ≥ 0`. The six cases are a literal, a factorial, a derangement, a power, a sum with an irrational one-four operand, or a split into rational operands or factors with a cancelling irrational sum.
- **Targets above 100.** In `ThreeFours.writes_three_iff_descent_above_100`, either `n = 444`, there is a final binary operation up to signs and roots, or some `m < n` can be written with three fours and satisfies `m! = n`, `D(m) = n`, or `D(m) = n²`. Here `D(m)` counts derangements.

Every recursive three-four query in the last case decreases the target. The binary case still quantifies over real values and unbounded root depths. A decision procedure for all targets remains open here.

In particular, for $n>100$, the unary predecessors satisfy

```math
m<n \quad\text{and}\quad \bigl(m! = n \quad\text{or}\quad D(m)=n \quad\text{or}\quad D(m)=n^2\bigr).
```

## Lean

`Proofs.Expressions.Real.ThreeFoursReduction.proof` combines the three equivalences in `ThreeFours.NormalForms`. The [real reduction lemmas](../../../../Math/ThreeFours/RationalProjection.lean) handle the two-four operands. The [derangement bound](../../../../Math/ThreeFours/Exclusion.lean) limits the possible root depths of a final derangement.

After the [repository setup](../../../../README.md), run `lake build Proofs.Expressions.Real.ThreeFoursReduction.Proof`.
