# Which values can 4, 44 and 444 reach?

With the literals 4, 44 and 444, the reachable natural numbers are **exactly the nonempty sums of squares greater than one**. Equivalently, they are the numbers `4a + 9b` with natural `a, b` and `a + b > 0`.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Grammar](../../Math/Shared/NaturalExpressions/Tree.lean) · [OEIS A078137](https://oeis.org/A078137)

The operations are addition, multiplication, natural exponentiation, factorial and derangement `D`. Each literal costs its number of written digits. The theorem allows every finite budget. The complete list of unreachable natural numbers is **0, 1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23**.

## Why two generators suffice

- The smallest literal is 4, and every literal is divisible by 4. The [alphabet theorem](../../Math/Shared/NaturalExpressions/Alphabet.lean) reduces reachability to nonempty sums of 4 and `D(4) = 9`.
- Both generators are squares. Every even square greater than one is a positive multiple of 4. Every odd square greater than one equals 9 plus a nonnegative multiple of 4. [Squares](../../Math/Digits/Squares.lean) proves both directions.
- For `n ≥ 24`, take `b = n mod 4` and `a = ⌊n/4⌋ − 2b`. The [construction](../../Math/Digits/Semigroup.lean) gives an expression using `a + b` fours.

The construction need not minimize cost. For example, 24 is a sum of six fours, while `4!` costs one.

The Lean theorem `Proofs.SumsOfSquares.proof` combines `support`, `A078137` and `missing` in `ThreeFours.Quotient.Simple`. Run `lake build Proofs.SumsOfSquares.Proof` from the repository root.
