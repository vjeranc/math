# When does x² + y cost only two literals?

Give each occurrence of `x` or `y` unit cost. Suppose both are natural numbers at least 4 and **x² + y < D(min(x, y))**, where `D` counts derangements. The least cost is **two if y = x² and three otherwise**.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Grammar](../../Math/Shared/NaturalExpressions/Tree.lean)

For example, take `x = 6`. With `y = 36`, the target 72 is just 36 + 36. With `y = 37`, the target 73 requires three occurrences, as in 6 × 6 + 37. Both targets are below `D(6) = 265`.

## Why the threshold matters

The grammar allows addition, multiplication, natural exponentiation, factorial and derangement. Below the stated threshold, [`strip`](../../Math/Shared/NaturalExpressions/Specialize.lean) reduces any expression to a sum and product formula of equal cost.

A [single occurrence](../../Math/Digits/Parabola.lean) gives only `x` or `y`. With two occurrences the possibilities reduce to three sums and three products. Only `y + y` can equal the target, precisely when `y = x²`. The expression `x × x + y` always supplies the three-occurrence upper bound.

The Lean theorem `Proofs.Parabola.proof` uses `ThreeFours.Quotient.Letters.Specialize.parabola`. Run `lake build Proofs.Parabola.Proof` from the repository root.
