# The unique smallest alphabet preserving every minimum

A set of decimal digits preserves the minimum cost of **every natural number** exactly when it contains **{3, 4, 5, 7, 8}**. Consequently this is the unique such set of size at most five.

The [natural-number grammar](../../Math/Shared/NaturalExpressions/Tree.lean) counts each digit occurrence once. Digits may be repeated. The operations are addition, multiplication, natural exponentiation, factorial and derangement D. The [statement](Statement.lean) uses [the full ten-digit cost and its restriction](../../Math/Digits/Basis.lean).

## Proof

1. **Sufficiency.** The missing digits are all attainable at unit cost. Use 3! = 6, D(4) = 9 and the chain D(3) = 2, D(2) = 1, D(1) = 0. [Leaf substitution](../../Math/Shared/NaturalExpressions/Leaves.lean) replaces every occurrence without changing its value or cost.
2. **Necessity.** Each required digit has [minimum one](../../Math/Digits/Basis.lean) with the full alphabet. A binary operation costs at least two. The factorial outputs below 9 are 1, 2 and 6. The derangement outputs below 9 are 0, 1 and 2. Hence a one-digit expression for 3, 4, 5, 7 or 8 has to use that digit itself.

[Proof.lean](Proof.lean) proves `classification`, `unique_smallest` and `Proofs.MinimalAlphabet34578.proof`. Run `lake build Proofs.MinimalAlphabet34578.Proof`.

Compare [mere reachability](../DigitCoverage/README.md), a [single target needing five distinct digits](../FiveDigits8567/README.md), and the [cost of 91 under these rules](../NinetyOneGrammars/README.md).
