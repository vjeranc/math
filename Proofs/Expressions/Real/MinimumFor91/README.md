# The minimum for 91 is four

[Statement](Statement.lean) · [Proof](Proof.lean)

In [May 1912, p. 290](https://archive.org/details/sim_mathematical-gazette_1912-05_6_98/page/290/mode/1up), W. W. Rouse Ball reported three-four constructions for every number from 1 through 100 except 91. See the [history of the puzzle](../../../../Math/ThreeFours/History.md) for Ball and Oscar Eckenstein’s method.

**Three fours cannot express 91** under the [real-valued rules](../ThreeFoursGaps/README.md#rules). Four suffice.

$$\frac{4}{0.\overline{4}-0.4}+D(\sqrt{4})=90+1=91.$$

The repeating decimal is 4/9, the terminating decimal is 2/5, and the number of derangements of two objects is 1.

| Result in `ThreeFours.NinetyOne` | What it proves |
|---|---|
| [`upper` and `lower`](Cost.lean) | Four fours suffice and a representation needs at least three. |
| [`not_writable_with_three_fours` and `minimum_fours_eq_four`](Result.lean) | Three fours are impossible. Four is the least attainable cost. |

## How the lower bound works

[The real-power reduction](Reduction91.lean) uses the same [decomposition of the last operation](../../../../Math/ThreeFours/Last.lean) and [projection of the operands](../../../../Math/ThreeFours/README.md#how-the-exclusions-share-a-proof) as the [infinite family](../ThreeFoursGaps/README.md). [The final split](Sharp.lean) proves that a three-four expression would force one of two conditions.

- **`Cut 91`** gives a rational split of a repeated square of 91. [Reduction to products](Additive.lean), [nonpositive valuations at 199](NonpositiveValuationProducts.lean) and [the final sum argument](FinalSumContradiction.lean) constrain the possible factors.
- **`Common`** records the case where irrational inputs share a radical and cancel. If the outer digit has zero or negative valuation at 199, [eight modular tests](SharedRadicalResidues.lean) rule out this case. Each prime has a [separate certificate](RadicalCertificates/) checked against the same [row conditions](RadicalCertificates/Rows.lean). For positive valuation, [factorial growth and spacing](SharedRadicalGrowth.lean) exclude it.

[Result](Result.lean) rules out both conditions. This includes arbitrary finite unary chains and irrational intermediate values. The [first hundred proof](../FirstGap91/README.md) supplies the other 99 expressions independently of the lower bound.

The lower bound uses the [Schanuel export](../../../../Exports/Schanuel/README.md) for powers such as $4^{4^{\sqrt{\sqrt{4}}}}$. The exponent of the outer power can itself be transcendental. The [nested-power lemma](../../../../Math/ThreeFours/Radicals.lean) handles that case.

```lean
import Proofs.Expressions.Real.MinimumFor91.Proof
open ThreeFours.NinetyOne

#check not_writable_with_three_fours
#check minimum_fours_eq_four
```

Import [`Proofs.Expressions.Real.MinimumFor91.Proof`](Proof.lean) after [setting up the project](../../../../README.md#checking-the-proofs). The related [4 and 7 price formula](../../Natural/LiteralPrices91/README.md) uses a different grammar. See also the [comparison across grammars](../../CompareGrammars91/README.md).

## Checking the residue tables

A residue table is a finite list of obligations. For example, [the additive sieve](AdditiveSieve.lean) must check every one of 14 possible target residues against every candidate one-four magnitude, for both signs. The theorem `Simple.left` splits the outer list into rows. Each call to `decide +kernel` checks a single row, so Lean can release intermediate reductions before starting the next one.

The [product](ProdCheck.lean) and [division](LowDiv.lean) checks use the same method. Lean reads the target values from the lists computed for each modulus. A change to a list changes the obligations automatically.

[DerSum](DerSum.lean) and [Square](Square.lean) use the [same signed derangement test](../../../../Math/ThreeFours/DerangementMasks.lean) as the infinite family. Modulo $q$, shifting $n$ by $q$ multiplies $D(n)$ by $(-1)^q$. Including the sign in $(-1)^n D(n)$ cancels this factor. Checking the first $q$ inputs therefore covers every residue, even for odd $q$.

For larger tables, the shared lemma [`List.forall_mem_of_halves`](../../../../Math/Shared/FiniteChecks.lean) splits the rows into two consecutive groups. The [joint radical check](SharedRadicalResidues.lean) applies it twice, giving four smaller checks. The proof that the halves concatenate to the original list ensures every row is covered, including the middle row of an odd-length list.
