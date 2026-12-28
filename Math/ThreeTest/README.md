# Reducing three-four expressions

For every positive integer `n`, [`form_iff`](ThreeForms.lean) describes exactly when `n` can be written with three fours in the [real grammar](../Shared/RealFours.lean). It allows arbitrary intermediate values and any finite number of square roots.

After removing signs and square roots, the remaining expression has magnitude `n^(2^k)` for some `k ≥ 0`. It ends in a literal, a factorial, a derangement, a power, a sum with an irrational one-four operand, or a split described in [RealReduction.lean](RealReduction.lean). For rational two-four values, [`projection_iff`](ThreeForms.lean) works in both directions because the projection keeps a witness for each factorial or derangement input.

For **`n > 100`**, [`descent_iff`](UnaryDescent.lean) gives three alternatives.

- `n = 444`.
- A final binary operation combines a one-four expression and a two-four expression, up to signs and roots.
- Some `m < n` can be written with three fours and satisfies `m! = n`, `D(m) = n`, or `D(m) = n²`, where `D(m)` counts derangements.

Every recursive three-four query in the last alternative decreases the target. The binary alternative still quantifies over real values and unbounded root depths, so a decision procedure for all targets remains open here.

Import `Math.ThreeTest` and use the namespace `ThreeFours.ThreeTest`. The two equivalences in [ThreeForms.lean](ThreeForms.lean) use the [Schanuel setup](../../README.md).
