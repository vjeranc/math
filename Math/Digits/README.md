# Which digits do shortest expressions need?

The single digit **3** can generate every natural number. Keeping the shortest possible length for **every** target requires all five digits **3, 4, 5, 7 and 8**. Even if you choose the digits separately for each target, **8,567** needs five distinct digits at its shortest length.

## Rules and questions

The [expression tree](../Shared/NaturalExpressions/Tree.lean) starts with allowed numbers called *literals*. Addition, multiplication and natural exponentiation combine two expressions. Factorial and derangement `D` are free unary operations. Here `D(n)` counts permutations of `n` objects fixing none of them, and `0⁰ = 1`. Every intermediate value is a natural number.

For a decimal alphabet each leaf is a single digit costing one. Repeated digits count each time. For example, `7 × (4 + D(4))` uses **three occurrences** but only **two distinct digits**. A set of allowed digits can therefore preserve reachability while increasing the minimum length.

| Question | Answer and proof |
|---|---|
| Which alphabets reach every target? | [Those containing 0, 1, 2 or 3](../../Proofs/Expressions/Natural/AlphabetCoverage/README.md) |
| Which preserve every minimum? | [Exactly the supersets of {3, 4, 5, 7, 8}](../../Proofs/Expressions/Natural/MinimalAlphabet34578/README.md) |
| Can a single target force all five digit classes? | [Every shortest expression for 8,567 does](../../Proofs/Expressions/Natural/FiveDistinctDigits8567/README.md) |
| What if the only literals are 4, 44 and 444? | [The reachable values are nonempty sums of 4 and 9](../../Proofs/Expressions/Natural/SumsOfSquares/README.md) |
| What if 4 and 7 have different prices? | [Four candidate expressions give the minimum for 91 at every price](../../Proofs/Expressions/Natural/LiteralPrices91/README.md) |
| How does the minimum for 91 change with the rules? | [Three, four or six occurrences](../../Proofs/Expressions/CompareGrammars91/README.md) |
| What if the values of two unit-cost literals vary? | [A two-occurrence shortcut for x² + y on the parabola y = x²](../../Proofs/Expressions/Natural/SquarePlusLiteral/README.md) |

These are questions developed in this project while varying the rules of the [real four puzzle](../../Proofs/Expressions/Real/ThreeFoursGaps/README.md#rules). The case of 4, 44 and 444 identifies a previously recorded integer sequence. [The proof guide](../../Proofs/Expressions/Natural/SumsOfSquares/README.md) distinguishes the OEIS results from the expression question.

## Reusing the library

Import [`Math.Digits`](../Digits.lean) for these modules or start from the [general theory of natural expressions](../Shared/NaturalExpressions/README.md).

| Module | What to use |
|---|---|
| [Basis](Basis.lean) | `available` tests one cost, `covers` asks about every target and `preserves` compares minima with the full decimal alphabet. `available_iff_cost` identifies the same costs in the [priced literal grammar](../Shared/NaturalExpressions/README.md) with the alphabet built into the leaf rule. |
| [Interpretations](Interpretations.lean) | Transfer expressions between restricted digit sets, priced literals and real operations. |
| [LiteralPrices](LiteralPrices.lean) | `reprice` changes the prices of 4 and 7 on the same expression tree. |
| [Parabola](Parabola.lean) | Interpret a two-variable polynomial at two supplied literals. |
| [Semigroup](Semigroup.lean) and [Squares](Squares.lean) | Construct sums of 4 and 9 and convert between them and sums of squares. |
