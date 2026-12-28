# How the rules change the minimum for 91

[Statement](Statement.lean) · [Proof](Proof.lean)

| Values and allowed digits | Minimum | Witness |
|---|---:|---|
| Natural numbers, all ten digits | 3 | 7 × (4 + D(4)) |
| Natural numbers, {3, 4, 5, 7, 8} | 3 | 7 × (4 + D(4)) |
| Real four puzzle, only 4 | 4 | $4/(0.\overline4-0.4)+D(\sqrt4)$ |
| Natural numbers, only 4 | 6 | 4 × 4 × 4 + D(4) + D(4) + D(4) |

D counts derangements. The [natural rules](../../Math/Digits/README.md) allow addition, multiplication, natural powers, factorial and D. The [real rules](../ThreeFoursNonUniversal/README.md#rules) additionally allow signs, square roots, subtraction, division, real powers and decimal notation. Several rules change together.

## Why these are exact

- [Digits](Digits.lean) excludes cost two. Single-digit values up to 91 lie in 0 through 9, 24 and 44. None of their sums or products equals 91. A nontrivial power divisible by 7 would be divisible by 49. Factorial and derangement cannot produce 91. The [alphabet theorem](../MinimalAlphabet34578/README.md) then transfers the minimum to the five-digit alphabet.
- The [real puzzle proof](../NinetyOne/README.md) gives four. [Interpretation of expression trees](../../Math/Shared/NaturalExpressions/Realization.lean) shows that any natural expression using only 4 is also valid at the same cost under the real rules. Hence the lower bound of four transfers to natural expressions.
- [Fours](Fours.lean) sharpens that bound to six with the [price formula](../LiteralPrices91/README.md). Set the cost of 4 to one and of 7 to four. Even with the extra literal, the cheapest expression costs six. The witness in the table attains six without using 7.

After the [external proof setup](../../README.md#checking-the-proofs), run `lake build Proofs.NinetyOneGrammars.Proof`.
