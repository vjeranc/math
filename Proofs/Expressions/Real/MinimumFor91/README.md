# The minimum for 91 is four

[Statement](Statement.lean) · [Proof](Proof.lean)

In [May 1912, p. 290](https://archive.org/details/sim_mathematical-gazette_1912-05_6_98/page/290/mode/1up), W. W. Rouse Ball reported three-four constructions for every number from 1 through 100 except 91. See the [history of the puzzle](../../../../Math/ThreeFours/History.md) for Ball and Oscar Eckenstein’s method.

**Three fours cannot express 91** under the [real-valued rules](../ThreeFoursGaps/README.md#rules). Four suffice.

```math
\frac{4}{0.\overline{4}-0.4}+D(\sqrt{4})=90+1=91.
```

The repeating decimal is 4/9, the terminating decimal is 2/5, and the number of derangements of two objects is 1.

| Result in `ThreeFours.NinetyOne` | What it proves |
|---|---|
| [`upper` and `lower`](Cost.lean) | Four fours suffice and a representation needs at least three. |
| [`not_writable_with_three_fours` and `minimum_fours_eq_four`](Result.lean) | Three fours are impossible. Four is the least attainable cost. |

## How the lower bound works

[The real-power reduction](Reduction91.lean) uses the same [decomposition of the last operation](../../../../Math/ThreeFours/Last.lean) and [projection of the operands](../../../../Math/ThreeFours/README.md#how-the-exclusions-share-a-proof) as the [infinite family](../ThreeFoursGaps/README.md). [The final split](Sharp.lean) proves that a three-four expression would force one of two conditions.

- **`Cut 91`** gives a rational split of a repeated square of 91. [Reduction to products](Additive.lean), [nonpositive valuations at 199](NonpositiveValuationProducts.lean) and [the final sum argument](FinalSumContradiction.lean) constrain the possible factors.
- **`Common`** records the case where irrational inputs share a radical and cancel. If the outer digit has zero or negative valuation at 199, [eight modular tests](RadicalCertificates/Intersection.lean) rule out this case. Each prime has a [separate certificate](RadicalCertificates/) checked against the same [row conditions](RadicalCertificates/Rows.lean). For positive valuation, [factorial growth and spacing](SharedRadicalGrowth.lean) exclude it.

[Result](Result.lean) rules out both conditions. This includes arbitrary finite unary chains and irrational intermediate values. The [first hundred proof](../FirstGap91/README.md) supplies the other 99 expressions independently of the lower bound.

[Height](Height.lean) identifies the invariant $J(x)=\log x-v_7(x)\log 91$ with the logarithm of the [rational representative](../../../../Math/ThreeFours/TargetScale.lean). For $x,y>0$ rational, `Geo.J_eq_iff` gives

```math
J(x)=J(y) \iff x/y=91^k\text{ for some }k\in\mathbb Z.
```

[Linked](Balance.lean) further requires $|k|$ to be a power of two. The [derangement gap](DerangementGap.lean) is used both to exclude a final derangement and to bound the quotients in [DerRatio](DerRatio.lean). In $D(m)=91^k b$ with $k,b>0$, either $b=163$ or $m ≥ 20$ and $b>(m-4)!$. Taking $b=1$ rules out a pure power.

The lower bound uses the [Schanuel export](../../../../Exports/Schanuel/README.md) for powers such as $4^{4^{\sqrt{\sqrt{4}}}}$. The exponent of the outer power can itself be transcendental. The [nested-power lemma](../../../../Math/ThreeFours/Radicals.lean) handles that case.

```lean
import Proofs.Expressions.Real.MinimumFor91.Proof
open ThreeFours.NinetyOne

#check not_writable_with_three_fours
#check minimum_fours_eq_four
```

Import [`Proofs.Expressions.Real.MinimumFor91.Proof`](Proof.lean) after [setting up the project](../../../../README.md#checking-the-proofs). The related [4 and 7 price formula](../../Natural/LiteralPrices91/README.md) uses a different grammar. See also the [comparison across grammars](../../CompareGrammars91/README.md).

## Checking the residue tables

The [shared translation](../../../../Math/ThreeFours/README.md#one-translation-for-91-and-the-infinite-family) moves the one-four operand to the target side. [Additive](Additive.lean) verifies that 91 belongs to both shared charts. Squaring then covers every target $91^{2^k}$. The [derangement check](DerSum.lean) supplies the certificate for 91. The [shared quotient argument](../../../../Math/ThreeFours/QuotientGeometry.lean) applies because 91 is odd, is 3 modulo 11, vanishes modulo 13 and is $-1$ modulo 23. See [why these primes work](../../../../Math/ThreeFours/README.md#why-these-primes-work) for the exact squaring periods and the role of each prime.

The [additive](../../../../Math/ThreeFours/AdditiveSieve.lean) and [product](ProdRight.lean) checks use [`unordered_pairs`](../../../../Math/ThreeFours/ResidueSieve.lean). Swapping the two residues preserves their sum and product and negates their difference. The label is unchanged by negation. For 106 magnitudes, checking $106\cdot107/2=5{,}671$ pairs therefore covers both orders, including equal operands.

The [shared radical](Rad.lean) has a different symmetry. If $Xq^h=Y$ and $X(1+q)^h=Q$, then

```math
Y(q^{-1})^h=X,\qquad Y(1+q^{-1})^h=Q.
```

Both operands are positive, so $q ≠ 0$. [`Coordinates.swap`](Rad.lean) preserves exactly the equations needed by the residue tests. This lets the [intersection](RadicalCertificates/Intersection.lean) check 17,205 unordered pairs of 185 residues without assuming that reducing a rational number modulo a prime preserves its order.

The kernel checks the table entries with `decide +kernel`. [`List.forall_mem_of_halves`](../../../../Math/Shared/FiniteChecks.lean) splits large lists into smaller checks to limit peak memory.
