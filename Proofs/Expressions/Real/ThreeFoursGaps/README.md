# Infinitely many integers are missing with three fours

There are arbitrarily large positive integers that cannot be expressed with exactly three copies of 4. In particular, three fours do **not** suffice for every positive integer. The separate [first hundred proof](../FirstGap91/README.md) identifies the first gap.

[Statement](Statement.lean) · [Proof](Proof.lean)

## Origin

Arkadiusz Wesolowski’s [OEIS A242465](https://oeis.org/A242465) (2014) asks for the minimum number of symbols and operators with exactly three fours. Before one can minimize that number, an expression must exist. Here we study that existence question. The [historical record](../../../../Math/ThreeFours/History.md) includes the three-four constructions of 1912 and the effect of allowing logarithms.

## Rules

[`ThreeFours.Writes k x`](../../../../Math/Shared/RealFours.lean) means a finite expression for the real value x using exactly k fours. A single 4 can mean 4, 0.4 or the repeating decimal $0.\overline4$. The literal table also allows two or three fours together, with an optional decimal point and repeating suffix.

Signs and square roots are free, as are factorial and derangement D on natural inputs. Addition, subtraction, multiplication, division and powers charge for both operands. Division requires a nonzero denominator. The definition `PowOK` specifies the power domain, including the odd-denominator rule for negative bases. There is no floor operation, rationality requirement, depth limit or size cutoff. Since D(√4) = 1, any expression can be padded by one four.

## Theorems

All names are in the namespace `ThreeFours`.

| Lean result | Meaning |
|---|---|
| [`three_fours_not_universal`](Result.lean) | The universal claim is false. |
| [`infinitely_many_missing`](Result.lean) | For every bound there is a larger missing integer. |
| [`missing_from`](Result.lean) | Every member of the family below is missing once L ≥ A(6). |
| [`SmallerWitness.identity` and `SmallerWitness.missing`](Witness.lean) | At the first certified index, the multiplier can be written explicitly. |

Start with A(0) = 4 and set A(i+1) = A(i)!. [Family](../../../../Math/ThreeFours/Family.lean) uses the Chinese remainder theorem to choose a positive bounded multiplier c(L) for

```math
N(L)=2^L\,59^{1000L+1}\,c(L).
```

This construction forces the same finite collection of residue tests to work for every L in the stated range.

The [shared argument for powers](../../../../Math/ThreeFours/README.md#how-the-exclusions-share-a-proof) uses the weight $v_{59}-1000v_2$, which takes the value 1 at $N(L)$. If an irrational sum on the target axis splits into two one-four terms, each nonzero term is a rational multiple of the sum. [Separation](Separation.lean) shows that each multiplier has positive 199-adic valuation. Their sum would have positive valuation too, whereas the multipliers add to 1.

## Proof route

1. [Unary](../../../../Math/ThreeFours/Unary.lean) constrains single-four values. [Radicals](../../../../Math/ThreeFours/Radicals.lean) tracks rational values and the square roots above them. [TwoDigit](../../../../Math/ThreeFours/TwoDigit.lean) reduces two-four expressions to a description that retains unbounded root depths.
2. The [shared translation](../../../../Math/ThreeFours/README.md#one-translation-for-91-and-the-infinite-family) reduces the rational sum case to a quotient whose denominator has positive valuation at 199. [Separation](Separation.lean) supplies the derangement certificate. The [shared quotient argument](../../../../Math/ThreeFours/QuotientGeometry.lean) then excludes that quotient for every $L>0$ using [two alternating sets of residues](../../../../Math/ThreeFours/README.md#avoiding-the-depth-table-for-large-denominators). The full proof still uses $L\ge A(6)$. [AlignedSums](../../../../Math/ThreeFours/AlignedSums.lean) and [Cancellation](../../../../Math/ThreeFours/Cancellation.lean) handle sums sharing a radical. [Growth](../../../../Math/ThreeFours/Growth.lean) compares prime exponents and logarithms to exclude the remaining unbounded cases.
3. [Separation](Separation.lean) joins those arguments at the final operation. The theorem `missing_of_schanuel` takes the transcendence result as an explicit hypothesis. [Result](Result.lean) supplies its [kernel-checked proof](../../../../Exports/Schanuel/README.md).

Import [`Proofs.Expressions.Real.ThreeFoursGaps.Proof`](Proof.lean) for the full result. The [general reductions](../ThreeFoursReduction/README.md) explain what can be done for an arbitrary target. The family theorem does not classify every missing number.
