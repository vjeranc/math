# Why 91 can cost three, four or six digits

The minimum for 91 depends on both the allowed digits and the operations. This project compares four choices using the same cost measure, the number of digit occurrences.

[Statement](Statement.lean) · [Proof](Proof.lean)

| Values and allowed digits | Minimum | Witness | Lean theorem |
|---|---:|---|---|
| Natural numbers, all ten digits | 3 | 7 × (4 + D(4)) | [`digits91`](Digits.lean) |
| Natural numbers, {3, 4, 5, 7, 8} | 3 | 7 × (4 + D(4)) | [`basis91`](Digits.lean) |
| Real numbers, only 4 | 4 | $4/(0.\overline4-0.4)+D(\sqrt4)$ | [`minimum_91_real_fours`](Proof.lean) |
| Natural numbers, only 4 | 6 | 4 × 4 × 4 + D(4) + D(4) + D(4) | [`onlyFour`](Fours.lean) |

`D` counts derangements. The [natural rules](../../../Math/Digits/README.md) allow addition, multiplication, natural powers, factorial and `D`. The [real rules](../Real/ThreeFoursGaps/README.md#rules) additionally allow signs, square roots, subtraction, division, real powers and decimal notation.

## Why the bounds are exact

- With all decimal digits, any single-digit value at most 91 belongs to 0 through 9, 24 or 44. No two such values sum or multiply to 91. A nontrivial power divisible by 7 would be divisible by 49. Factorial and derangement cannot produce 91. The [alphabet theorem](../Natural/MinimalAlphabet34578/README.md) then carries the minimum over to the five-digit alphabet.
- The [real puzzle proof](../Real/MinimumFor91/README.md) gives four. [Interpretation of expression trees](../../../Math/Shared/NaturalExpressions/Realization.lean) embeds every natural expression using only 4 into the real grammar at the same cost, so four is a lower bound in the last row too.
- To sharpen that bound to six, [price 4 at one and 7 at four](../Natural/LiteralPrices91/README.md). The cheapest expression costs six even with the extra literal available. The final row attains six without using 7.

## Historical context

The real puzzle draws on W. W. Rouse Ball’s [*Four Fours. Some Arithmetical Puzzles*](https://www.cambridge.org/core/journals/mathematical-gazette/article/abs/four-fours-some-arithmetical-puzzles/18FFB824E97D8C43DDEC1A83EA51D6D7) (1912). Arkadiusz Wesolowski’s [OEIS A242465](https://oeis.org/A242465) fixes exactly three fours and minimizes the number of symbols and operators. The table above asks a different question by minimizing digit occurrences under explicitly specified rules.

After the [external proof setup](../../../README.md#checking-the-proofs), run `lake build Proofs.Expressions.CompareGrammars91.Proof` to check `Proofs.Expressions.CompareGrammars91.proof`.
