# When do two literals suffice for x² + y?

In this project we vary two **literal values** while keeping the cost of each occurrence equal to one. The inputs may have multiple decimal digits. The target `x² + y` always has the three-occurrence expression `x × x + y`.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Natural expression rules](../../../../Math/Digits/README.md)

For natural numbers `x, y ≥ 4`, suppose `x² + y < D(min(x, y))`, where `D` counts derangements. Then

```math
C_{x,y}(x^2+y)=
\begin{cases}
2 & \text{if } y=x^2,
\\ 3 & \text{otherwise.}
\end{cases}
```

For example, take `x = 6`. With `y = 36`, the target 72 is just 36 + 36. With `y = 37`, the target 73 requires three occurrences, as in 6 × 6 + 37. Both targets are below `D(6) = 265`.

## Why the threshold matters

The operations are addition, multiplication, natural exponentiation, factorial and derangement. Every subexpression has value at least the smaller literal. The [`strip` theorem](../../../../Math/Shared/NaturalExpressions/Specialize.lean) shows that a power, factorial or derangement would already reach the threshold. Only addition and multiplication remain.

A [single occurrence](../../../../Math/Digits/Parabola.lean) gives either `x` or `y`. With two occurrences there are three possible sums and three possible products. Only `y + y` can equal the target, precisely when `y = x²`.

`Proofs.Expressions.Natural.SquarePlusLiteral.two_literals_iff_square` gives the shortcut criterion. `Proofs.Expressions.Natural.SquarePlusLiteral.proof` gives the minimum in both cases. Run `lake build Proofs.Expressions.Natural.SquarePlusLiteral.Proof`. Compare [changing prices while keeping literal values fixed](../LiteralPrices91/README.md).
