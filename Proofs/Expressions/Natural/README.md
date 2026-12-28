# Natural expressions and digit sets

[Import `Proofs.Expressions.Natural`](../Natural.lean) for the six results below. The [operations](../../../Math/Digits/README.md) are addition, multiplication, natural powers, factorial and derangement. A digit can be used repeatedly.

## Which digits are necessary?

The answer depends on what the alphabet must preserve.

| Requirement | Result |
|---|---|
| Reach every natural number | [A single digit from 0 through 3 suffices. Every universal alphabet contains one.](AlphabetCoverage/README.md) |
| Preserve every minimum available with the ten decimal digits | [The alphabet must contain 3, 4, 5, 7 and 8. Those five suffice.](MinimalAlphabet34578/README.md) |
| Choose digits separately for each target | [Every shortest expression for 8,567 still needs five distinct digits.](FiveDistinctDigits8567/README.md) |

## What changes with the literals?

- [Pricing 4 and 7](LiteralPrices91/README.md) gives the exact cost of 91 for all nonnegative integer prices. The [comparison across grammars](../CompareGrammars91/README.md) combines this formula with the alphabet theorem and the real four puzzle.
- [The target $x^2+y$](SquarePlusLiteral/README.md) has a two-literal shortcut precisely when $y=x^2$ under the stated size bound.
- [Sums of squares · A078137](SumsOfSquares/README.md) characterizes reachability with the three literals 4, 44 and 444.

The [shared library](../../../Math/Shared/NaturalExpressions/README.md) develops the substitution and cost arguments independently of these choices of literals.
