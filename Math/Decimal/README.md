# Decimal expressions

Import [`Math.Decimal`](../Decimal.lean) for the library in the namespace `ThreeFours.Decimal`. See [the minimum for 284 and the arithmetic progression](../../Proofs/Expressions/Real/FreeDigits284/README.md) for the application.

- [Grammar](Grammar.lean) defines `Uses` for an exact multiset of digits and `Expr` for a digit count with a larger set of allowed literals. `Ink.allowed` lets a lower bound for `Expr` apply to any inventory.
- [Shape](Shape.lean) proves `Shape.one_iff` and `Shape.two_iff` for each one- or two-digit inventory. It tracks signs and arbitrary square-root depths explicitly and reduces the other unary operations to a graph on natural numbers. `Shape.two_fours` specializes the result to the original real puzzle.
- [Rules](Rules.lean) proves `one_iff` and `first_gap`. The natural numbers made with a single freely chosen digit are the closure of 0 through 9 under factorial and derangement. The first missing number is 10.

The shape theorems can be checked independently with `lake build Math.Decimal.Shape`.
