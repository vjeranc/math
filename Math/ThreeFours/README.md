# Infinitely many integers are missing with three fours

There are arbitrarily large positive integers that cannot be expressed with exactly three copies of 4. In particular, three fours do **not** suffice for every positive integer. The separate [proof for 91](../NinetyOne/README.md) identifies the first gap.

## Rules

[`ThreeFours.Writes k x`](../Shared/RealFours.lean) means a finite expression for the real value x using exactly k fours. A single 4 can mean 4, 0.4 or the repeating decimal $0.\overline4$. The literal table also allows two or three fours together, with an optional decimal point and repeating suffix.

Signs and square roots are free, as are factorial and derangement D on natural inputs. Addition, subtraction, multiplication, division and powers charge for both operands. Division requires a nonzero denominator. The definition `PowOK` specifies the power domain, including the odd-denominator rule for negative bases. There is no floor operation, rationality requirement, depth limit or size cutoff. Since D(√4) = 1, any expression can be padded by one four.

## Theorems

All names are in the namespace `ThreeFours`.

| Lean result | Meaning |
|---|---|
| [`answer`](Result.lean) | The universal claim is false. |
| [`infinitely_many_missing`](Result.lean) | For every bound there is a larger missing integer. |
| [`missing_from`](Result.lean) | Every member of the family below is missing once L ≥ A(6). |
| [`SmallerWitness.identity` and `SmallerWitness.missing`](Witness.lean) | At the first certified index, the multiplier can be written explicitly. |

Start with A(0) = 4 and set A(i+1) = A(i)!. [Family](Family.lean) uses the Chinese remainder theorem to choose a positive bounded multiplier c(L) for

$$N(L)=2^L\,59^{1000L+1}\,c(L).$$

This construction forces the same finite collection of residue tests to work for every L in the stated range.

## Proof route

1. [Unary](Unary.lean) constrains single-four values. [Radicals](Radicals.lean) tracks rational values and the square roots above them. [Family](Family.lean) reduces two-four expressions to a description that retains unbounded root depths.
2. [Residues](Residues.lean) excludes combinations by finite arithmetic. [Cancellation](Cancellation.lean) handles irrational factors that cancel, including sums sharing a radical. [Growth](Growth.lean) compares prime exponents and logarithms to exclude the remaining unbounded cases.
3. [Exclusion](Exclusion.lean) joins those arguments at the final operation. The theorem `missing_of_schanuel` takes the transcendence result as an explicit hypothesis. [Result](Result.lean) supplies its [kernel-checked proof](../../README.md#checking-the-proofs).

Import [`Math.ThreeFours`](../ThreeFours.lean) for the full result. The [general reductions](../ThreeTest/README.md) explain what can be done for an arbitrary target. The family theorem does not classify every missing number.

## Additional geometric results

- [ValuationRays](ValuationRays.lean) describes the exact set of triples of prime exponents at 199, 59 and 2 for positive rational one-four values. It is a union of vertical lattice rays. Every point has an integer witness. The same three coordinates do not determine the coordinates of a sum.
- [DepthGeometry](DepthGeometry.lean) recovers both root depths from a fixed scaling equation under the target test and nonunit hypotheses. It exhibits a collision at the unit.
- [Profile](Profile.lean) proves a common direction identity and a bound on the difference of slopes for the multiplicative cases.
