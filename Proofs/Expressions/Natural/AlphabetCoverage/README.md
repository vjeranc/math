# One small digit suffices to reach every natural number

A decimal alphabet generates every natural number **exactly when it contains at least one of 0, 1, 2 or 3**. Each digit can be reused.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Natural expression rules](../../../../Math/Digits/README.md)

This project asks which digits suffice when the length is unrestricted. It is enough to test the single target **1**. If the alphabet includes a digit below four, the following expressions each use just one digit, with `D` denoting derangement.

```math
0! = 1 = D(2) = D(D(3)).
```

With 1 available, `D(1) = 0` supplies zero and repeated addition gives every positive integer. Conversely, if every input is at least four, each allowed operation keeps the result at least four. The [general lemmas](../../../../Math/Shared/NaturalExpressions/Support.lean) `tiny` and `Rise.small_literal` prove these two directions for arbitrary literal prices. [`available_iff_cost`](../../../../Math/Digits/Basis.lean) transfers them to a decimal alphabet without changing the cost.

`Proofs.Expressions.Natural.AlphabetCoverage.covers_iff_reaches_one` gives the single-target test and `Proofs.Expressions.Natural.AlphabetCoverage.proof` gives the alphabet criterion. Run `lake build Proofs.Expressions.Natural.AlphabetCoverage.Proof`.

To preserve [the shortest length for every target](../MinimalAlphabet34578/README.md), five particular digits are necessary.
