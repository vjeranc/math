# Natural expressions over decimal digits

[The tree model](../Shared/NaturalExpressions/README.md) allows addition, multiplication, exponentiation (including 0⁰ = 1), factorial and derangement D. Each operand is an expression. In the unit-cost setting each occurrence of a digit costs one. All intermediate values are natural numbers.

[Import `Math.Digits`](../Digits.lean) for the reusable definitions and lemmas.

| Module | Meaning |
|---|---|
| [Basis](Basis.lean) | The ten-digit alphabet, the candidate set {3, 4, 5, 7, 8}, available costs and preservation of minima |
| [Interpretations](Interpretations.lean) | Interpret a restricted digit set in a priced or real expression grammar |
| [Quote](Quote.lean) | Reprice the same expression with different costs for 4 and 7 |
| [Parabola](Parabola.lean) | Polynomial specialization for two literals |
| [Semigroup](Semigroup.lean) and [Squares](Squares.lean) | Additive support and decomposition into squares |

Start with [which alphabets reach every natural number](../../Proofs/DigitCoverage/README.md), [which preserve every minimum](../../Proofs/MinimalAlphabet34578/README.md), or [why 8,567 needs five distinct digits](../../Proofs/FiveDigits8567/README.md). [The comparison for 91](../../Proofs/NinetyOneGrammars/README.md) uses the same natural tree under several choices of rules.
