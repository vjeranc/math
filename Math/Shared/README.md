# Shared library

Import [`Math.Shared`](../Shared.lean) for the full library, or import a module directly. The guides below link each abstraction to the proofs that use it.

| Module | What it provides | Used in |
|---|---|---|
| [FiniteChecks](FiniteChecks.lean) | Split a list into halves for independent kernel checks | [Three-four residue filters](../ThreeFours/Residues.lean), [certificates for 91](../../Proofs/Expressions/Real/MinimumFor91/README.md#checking-the-residue-tables) |
| [Minima](Minima.lean) | Least attainable costs, transfer of lower bounds, restriction to a subgrammar | [91](../../Proofs/Expressions/Real/MinimumFor91/Cost.lean), [digit alphabets](../Digits/Basis.lean), [certified minima](../../Proofs/Expressions/Real/MinimumTable/BatchMinima.lean) |
| [Realization](NaturalExpressions/Realization.lean) | Lift natural trees to real expressions by checking only their leaves | [Comparing costs for 91](../../Proofs/Expressions/CompareGrammars91/README.md) |
| [Graded](Graded.lean) | Expression trees over any additive resource, maps between cost systems and a separation criterion for lower bounds | [Decimal digits](../Decimal/README.md), [halfway test](Trees/Center.lean) |
| [Trees](Trees/README.md) | The halfway theorem, separators and shortest trees | General lower-bound arguments |
| [RealFours](RealFours.lean) | Decimal literals, valid real powers and the exact digit count `ThreeFours.Writes` | [Three fours](../ThreeFours/README.md), [91](../../Proofs/Expressions/Real/MinimumFor91/README.md), [certified minima](../FourCountBounds/README.md) |
| [RealTrees](RealTrees.lean) | A separate expression tree that computes its digit count and evaluates decimal placements and signed powers. `TreeAudit.real_iff` proves equivalence with `Writes`. | Checking the real grammar |
| [NaturalExpressions](NaturalExpressions/README.md) | Literal costs, evaluation, substitutions, finite truncation and price frontiers | [Digit sets and prices](../Digits/README.md) |
| [Derangements](Derangements.lean) | Congruences, periods and bounds for subfactorials | Both expression grammars |
| [FactorialRatio](FactorialRatio.lean) | A factorial ratio greater than one and coprime to three has at most two consecutive factors. | The infinite family and 91 |
| [Projection](Projection.lean) | Eliminating a common scale from two valuations and a logarithm | The three-fours growth estimates |
| [CollatzStaircase](CollatzStaircase.lean) | [Constructing the table](CollatzStaircase/README.md) for integer paths with either sign | [Relaxed Collatz and inverse rules](../Collatz/README.md) |

## Which cost model applies?

- In `ThreeFours.Writes`, a step such as square root is free, while a binary operation consumes both subexpressions. Intermediates are real.
- In the natural-expression library, each leaf has a price. The free unary operations are factorial and derangement. The binary operations are addition, multiplication and natural exponentiation.
- In `ThreeFours.Graded.Build`, the caller supplies the value type, costs, literals and operations. For example, an exact multiset of written digits can be mapped to its cardinality. A lower bound for that cardinality then applies to any prescribed inventory of that size.
