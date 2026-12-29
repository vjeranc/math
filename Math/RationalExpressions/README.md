# Rational expressions

## Repeated operands

Fix an operand $b$ and a leaf count $k$. The four binary operations are addition, subtraction, multiplication and division by a nonzero value. Every leaf has value $b$ and cost one. Intermediate values are rational and can be negative.

| Module | Result |
|---|---|
| [Grammar](Grammar.lean) | Specializes [graded derivations](../Shared/Graded.lean). A value has a fraction representation $a/d$ with $\lvert a\rvert\le B^k$ and $B\lvert d\rvert\le B^k$ whenever $B\ge\max(2,b)$. |
| [Magnitudes](Magnitude.lean) | Every nonnegative target can use entirely nonnegative intermediates at the same cost. The five outputs of a pair suffice. |
| [One and two holes](Context.lean) | A determinant restricts the possible denominators of an integer hit. The primitive-row case and the reciprocal sum have exact divisibility tests. |
| [Elimination](Elimination.lean) | Two resultants implement a binary relation given by a polynomial in the output and both inputs. Removing repeated factors preserves the represented set. |
| [Spectrum](Spectrum.lean) | The rational roots of $P_{b,k}$ are exactly the values of the grammar at cost $k$. |
| [Counting](Counting.lean) | A gcd with a product of distinct linear factors counts hits in any finite rational target set. |
| [First gap](FirstGap.lean) | The first nonzero forward difference and polynomial divisibility both detect the length of the initial covered interval. |

[Three results](../../Proofs/Expressions/Rational/RepeatedOperand/README.md) use the same polynomial. With $n$ copies of $n$ we can [count the attainable nonnegative integers](../../Proofs/Expressions/Rational/RepeatedOperand/CountIntegers/README.md) or [find the first missing positive integer](../../Proofs/Expressions/Rational/RepeatedOperand/FirstGapWithN/README.md). Keeping the value fixed at 9 gives the [first gap for n nines](../../Proofs/Expressions/Rational/RepeatedOperand/FirstGapWithNine/README.md).

## Consecutive inputs

The [consecutive input library](Consecutive/README.md) covers a different rule. Each $x+i$ is available at most once. The starting number $x$ varies while the number of inputs stays fixed. See the [six worked examples](../../Proofs/Expressions/Rational/ConsecutiveInputs/README.md).

## Testing combinations before expanding a polynomial

Each rational root $p/q$ is stored in lowest terms with $q>0$. Fix all the operands outside one subtree. Following the operations from that subtree to the root gives a fractional linear map

```math
F(p/q)=\frac{Ap+Bq}{Cp+Dq}.
```

All intermediate divisions have to be defined. If the result is an integer then $Cp+Dq$ divides $AD-BC$. Indeed, it divides both $p(AD-BC)$ and $q(AD-BC)$, and $p,q$ are coprime. When $C,D$ are coprime the determinant test is also sufficient for the final quotient with nonzero denominator. The [Lean lemma](Context.lean) also gives the normalized condition after a common factor is removed from the bottom row.

For two inputs $a/(gd)$ and $c/(ge)$ with $d,e$ coprime and both fractions reduced, an integer $h$ divided by their nonzero sum gives an integer exactly when $ae+dc$ divides $hg$. Negating $c$ covers differences. This turns the final integer restriction into a test on the operands before the sum is built.
