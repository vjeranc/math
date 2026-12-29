# Consecutive inputs

An input to the problem is a starting number $x$ and a width $k$. For example, $x=62$ and $k=5$ supply the numbers 62, 63, 64, 65 and 66. Each may be used at most once. The [worked examples](../../../Proofs/Expressions/Rational/ConsecutiveInputs/README.md) give the outputs and point to each individual result.

| Module | What it provides |
|---|---|
| [Grammar](Grammar.lean) | A tree records its input offsets. A legal tree repeats no offset and stays inside the window. Division by zero returns no value. |
| [Local replacements](Replacement.lean) | A change that preserves partial values and uses a subset of the original labels is valid inside larger legal trees and after shifting all offsets. See the [worked example](../../../Proofs/Expressions/Rational/ConsecutiveInputs/MatchedInputs/Exceptional.md). |
| [Stabilization](Stabilization.lean) | For each fixed target and width, all sufficiently late starts give the same answer to the question of reachability. This also fixes the first gap eventually. |
| [Coefficient budgets](CoefficientBudget.lean) | Bound integer coefficients in a translated variable. This is shared by the small-tree and degree-loss theorems. |
| [Small trees](SmallTree.lean) | Past an explicit threshold a subtree on at most half the labels cannot vanish accidentally. |
| [Regular values](Regular.lean) | Recover a value for the other child of a binary operation, even if a formula has a removable singularity. |
| [Magnitudes](Magnitude.lean) | Rebuild absolute values on disjoint subsets of the original labels without any free constants. |
| [Identity recovery](Recovery.lean) | All smaller targets stay available from the proposed cutoff. [Proof guide](../../../Proofs/Expressions/Rational/ConsecutiveInputs/IdentityRecovery/README.md) |
| [Raw fractions](RawFraction.lean) and [evaluation](RawEvaluation.lean) | Keep the uncanceled pair and ordinary degrees. Agreement at infinitely many defined starts gives a polynomial equation. |
| [Integer target polynomials](TargetPolynomial.lean) | Every defined hit gives a root of a single integer polynomial, at any nesting depth. |
| [Linear probes](ProbeDivisibility.lean) and [polynomial probes](PolynomialProbes.lean) | Combine divisibility tests at negative shifts or arbitrary polynomial factors, accounting for shared primes. [Worked examples](../../../Proofs/Expressions/Rational/ConsecutiveInputs/PolynomialProbes/README.md) |
| [Degree loss](DegreeLoss.lean) | Bound the leading coefficient of any numerator by its label range and degrees. [Twelve-label obstruction](../../../Proofs/Expressions/Rational/ConsecutiveInputs/DegreeObstruction/README.md) |
| [Interval of sums](Interval.lean) | For $k\ge4$ every window makes all integers from 0 to $\lfloor k^2/4\rfloor$. For positive targets, sums of disjoint differences suffice. |
| [Positional notation](Positional.lean) | For $k\ge4$, $b\ge2$ and $4n+b\le k+3$, every target through $b+b^2+\cdots+b^n$ can be made from disjoint differences at every start. |
| [Disjoint differences](DisjointDifferences.lean) | The greatest product of $r$ disjoint positive differences among $k$ consecutive inputs is $(k-r)^r$ when $2r\le k$. |
| [Matching](Matching.lean) | The sharp product bound still holds with each length raised to at least 2. Leaving a small offset unused costs at least one unit. |
| [Constant differences of products](ConstantProducts.lean) | If two disjoint products of shifts differ by a constant, some pairing of their offsets bounds its absolute value. |
| [One varying input](OneInput.lean) | Solve a tree back to a single input. If the remaining constants fit the matching bound, the [exact last start](../../../Proofs/Expressions/Rational/ConsecutiveInputs/MatchedInputs/README.md) follows at every width. |
| [Last witness](LastWitness.lean) | Dividing a remaining input by those differences gives an explicit late start at which a target is still attainable. |
| [Cutoff](Cutoff.lean) | Defines the first permanent start. Given coverage below $t$, bounds the cutoff and specifies the remaining exclusion needed to prove equality. |
| [Difference expressions](DifferenceExpression.lean) | Checks lists of expressions that give the same results at every start. The [specific list](../../../Proofs/Expressions/Rational/ConsecutiveInputs/Coverage.lean) belongs to the six proofs. |

## Reading a statement

In the namespace below, the arguments of a reachability statement are width, starting value and target. The arguments of a bound are width, proposed gap and proposed cutoff.

~~~lean
import Math.RationalExpressions.Consecutive
open RationalExpressions.Consecutive

#check Hits 5 61 7
#check Gap 5 62 7
#print GapBounds
~~~

For example, the [five-input theorem](../../../Proofs/Expressions/Rational/ConsecutiveInputs/FiveInputs/Proof.lean) proves the bounds with arguments 5, 7 and 62. Its field named *previous* gives an expression for 7 at 61. The field *sharp_iff* spells out exactly which further claim the separate polynomial check establishes.

## Why positional notation helps

Digits from 1 through $b$ let us write each positive target through $b+b^2+\cdots+b^n$ with at most $n$ digits. For instance $23=2\cdot 10+3$. Use one difference per digit and one more per multiplication by $b$. The packing lemma puts $r$ prescribed lengths of at most $b$ in a window of $2r+b-1$ inputs. Sort the lengths and take the first free left endpoint each time. The right endpoints then increase strictly.

For $b=10,n=2$, the width bound is 15. To make 23, take differences of lengths 2, 3 and 10 using offsets $(0,2),(1,4),(3,13)$. The same width covers every target through 110. Choosing $b$ near $k/\log k$ and $n=\lfloor(k+3-b)/4\rfloor$ yields a lower bound $k^{(1/4-o(1))k}$ on the first missing identity as $k$ grows. The finite inequalities are in Lean.
