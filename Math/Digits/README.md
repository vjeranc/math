# The unique smallest set of digits preserving every minimum

**The set {3, 4, 5, 7, 8} preserves the shortest expression length for every natural number. Every set with that property contains these five digits.**

An expression starts with individual decimal digits. Each occurrence costs one. The free operations are addition, multiplication, natural exponentiation (including 0⁰ = 1), factorial and derangement D (subfactorial). Both operands of a power are expressions. Intermediate values are natural numbers. The [tree definition](../Shared/NaturalExpressions/Tree.lean) excludes concatenation, subtraction, division and square roots. The theorem concerns the number of **distinct digits** in the allowed set. The same digit may occur many times.

## Two tests for a set of digits

| Goal | Exact condition | Lean theorem |
|---|---|---|
| Reach every natural number | Include at least one of 0, 1, 2, 3. | [`coverage`](Unique.lean) |
| Attain every minimum from the full ten-digit alphabet | Include 3, 4, 5, 7 and 8. | [`classification`](Unique.lean) |
| Attain every minimum with at most five available digits | Use exactly {3, 4, 5, 7, 8}. | [`unique_smallest`](Unique.lean) |

To see sufficiency, use 3! = 6 and D(4) = 9. Successive derangements of 3 give 2, 1 and 0. [Basis](Basis.lean) substitutes these one-digit expressions at every leaf, preserving both the value and the cost.

For necessity, consider each of the five targets 3, 4, 5, 7 and 8. Each costs one with the full alphabet. An expression costing one cannot contain a binary operation. The factorial outputs below 9 are 1, 2 and 6. The derangement outputs below 9 are 0, 1 and 2. Thus each target requires its own digit.

## One target needs all five kinds

Even when the allowed digits can be chosen separately for each target, 8,567 needs five distinct digits in a shortest expression.

```text
8567 = D(3!) × (4! + 7) + D(5) × 8
     =   265 × (24 + 7) +   44 × 8
```

[Target8567](Target8567.lean) proves `minimum` (five occurrences), `five_needed` (five distinct digits) and `all_classes` (one member from each of {0, 1, 2, 3, 6}, {4, 9}, {5}, {7}, {8}). The [checker](Cert.lean) uses possible values for one or two digits and excluded values for three to five. [Soundness](Sound.lean) proves that a checked table excludes every expression with up to five occurrences missing its class. The Lean kernel checks the five tables for [3](Test3.lean), [4](Test4.lean), [5](Test5.lean), [7](Test7.lean) and [8](Test8.lean).

All these declarations are in `ThreeFours.Quotient.Letters.Variety`. From the repository root, `lake build Math.Digits.Unique` checks the classification without the tables. Run `lake build Math.Digits` for the [whole development](../Digits.lean).

## Other literal choices

These examples use the [shared natural-expression library](../Shared/NaturalExpressions/README.md).

- [Quote](Quote.lean) proves that with 4 and 7 priced at natural numbers p and q, the minimum for 91 is min(6p, 2p + q, p + 4q, 8q).
- [Parabola](Parabola.lean) gives the unit-price minimum for x × x + y with literals x and y. When both are at least 4 and the target is below D(min(x, y)), the minimum is two if y = x² and three otherwise.
- [Semigroup](Semigroup.lean) allows 4, 44 and 444 as separate literals. Its positive reachable values are exactly the nonempty sums of 4 and 9. [Squares](Squares.lean) identifies these with nonempty sums of squares greater than one (A078137).
