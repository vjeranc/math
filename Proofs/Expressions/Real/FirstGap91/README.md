# The first gap is 91

In the [real four puzzle](../ThreeFoursGaps/README.md#rules), a positive integer through 100 is writable with exactly three fours if and only if it differs from 91. Thus 91 is the first positive gap.

[Ball’s 1912 table](https://archive.org/details/sim_mathematical-gazette_1912-05_6_98/page/290/mode/1up) supplied the historical interval. Write $E_3$ for the set of numbers writable with exactly three fours. The theorem `ThreeFours.NinetyOne.writable_with_three_fours_iff_ne_91` gives

```math
E_3\cap\{1,\ldots,100\}=\{1,\ldots,90\}\cup\{92,\ldots,100\}.
```

The two directions have separate dependencies. [Coverage](Coverage.lean) combines six [batches of witnesses](../../../../Math/FourCountBounds/BatchUpper.lean). Multiplication by a one-four expression for 1 brings shorter expressions to exactly three fours. The kernel checks that the batches cover the required range. See the [99 examples](Witnesses.md) for individual expressions. To exclude 91, [Proof](Proof.lean) invokes the [unrestricted lower bound](../MinimumFor91/README.md).

[Statement](Statement.lean) · [Proof](Proof.lean)

`ThreeFours.NinetyOne.least_positive_gap_for_three_fours` states the first-gap result. For the witnesses alone run `lake build Proofs.Expressions.Real.FirstGap91.Coverage`. For the full result run `lake build Proofs.Expressions.Real.FirstGap91.Proof` after the [external proof setup](../../../../README.md#checking-the-proofs).
