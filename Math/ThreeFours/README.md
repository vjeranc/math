# Single-four values, radicals and separations

[`Math.ThreeFours`](../ThreeFours.lean) builds on the [real grammar](../Shared/RealFours.lean). It supplies the common machinery for the [infinite family](../../Proofs/Expressions/Real/ThreeFoursGaps/README.md), [91](../../Proofs/Expressions/Real/MinimumFor91/README.md) and [arbitrary-target reductions](../../Proofs/Expressions/Real/ThreeFoursReduction/README.md).

[The history of three and four fours](History.md) traces the printed problems from Whitworth and Turton to Ball, Eckenstein and OEIS A242465. The [export index](../../Exports/README.md) lists the results that use Schanuel.

## Results

| Result | Import | Theorem in `ThreeFours` |
|---|---|---|
| [Infinitely many gaps](../../Proofs/Expressions/Real/ThreeFoursGaps/README.md) | `Proofs.Expressions.Real.ThreeFoursGaps.Proof` | `infinitely_many_missing` |
| [Lower bound for 91](../../Proofs/Expressions/Real/MinimumFor91/README.md) | `Proofs.Expressions.Real.MinimumFor91.Proof` | `NinetyOne.not_writable_with_three_fours` |
| [Minimum for 91](../../Proofs/Expressions/Real/MinimumFor91/README.md) | `Proofs.Expressions.Real.MinimumFor91.Proof` | `NinetyOne.minimum_fours_eq_four` |
| [First positive gap](../../Proofs/Expressions/Real/FirstGap91/README.md) | `Proofs.Expressions.Real.FirstGap91.Proof` | `NinetyOne.least_positive_gap_for_three_fours` |
| [Arbitrary target](../../Proofs/Expressions/Real/ThreeFoursReduction/README.md) | `Proofs.Expressions.Real.ThreeFoursReduction.Proof` | `writes_three_iff_normal_form` |
| [Certified minima](../../Proofs/Expressions/Real/MinimumTable/README.md) | `Proofs.Expressions.Real.MinimumTable.Proof` | `Batch.Lookup.minimum_of_mem_targets` |

## Reusable lemmas

| Module | What to import it for |
|---|---|
| [Unary](Unary.lean), [Radicals](Radicals.lean) | The structure of a single digit, iterated roots and rational powers |
| [Rational](Rational.lean) | Rational witnesses and their interpretation as real expressions |
| [Last](Last.lean) | `Writes.ending` removes outer roots and signs. For a binary operation it puts the one-four operand first, keeping both orders of division and exponentiation. |
| [TwoDigit](TwoDigit.lean), [Dilation](Dilation.lean), [Translation](Translation.lean) | Project two-four expressions through roots and combine them with a one-four operand |
| [Family](Family.lean) | Target tests and the Chinese remainder construction for infinitely many gaps |
| [ResidueCharts](ResidueCharts.lean), [ResidueSieve](ResidueSieve.lean) | Rational residues modulo composite numbers, repeated squaring and finite tests for whole families of powers |
| [ScalingResidues](ScalingResidues.lean), [DerangementMasks](DerangementMasks.lean) | Products and ratios of possible residues, and the period of the signed derangement sequence |
| [Residues](Residues.lean) | Residue certificates for the infinite family |
| [AlignedSums](AlignedSums.lean), [Cancellation](Cancellation.lean) | Common rational powers of radicals, cancellation and quadratic coordinates for sums |
| [PowerAxes](PowerAxes.lean) | Exclude rational powers of the target when the final operation is exponentiation |
| [Growth](Growth.lean), [Exclusion](Exclusion.lean) | Factorial growth, logarithmic gaps and the possible root depths of derangements |
| [SingleDigit](SingleDigit.lean) | Valuations along iterated pairs of derangements. Both the [table checker](../FourCountBounds/BatchCore.lean) and [91](../../Proofs/Expressions/Real/MinimumFor91/Ray.lean) use these lemmas. |

## Normal forms

[TwoDigit](TwoDigit.lean) tracks a two-four expression through any number of roots. `TwoDigit.Layer P` describes what can appear after squaring. The parameter `P` specifies the allowed rational points.

- `NormalForms.Inner` retains witnesses for the inputs to factorials and derangements. [RationalProjection](RationalProjection.lean) uses them to reconstruct expressions.
- `QDomain.Pair` permits every factorial and derangement input. This larger set suffices for exclusions. `NormalForms.Inner.toPair` forgets the witnesses and `NormalForms.Layer.toFace` lifts that implication to a whole layer.

[NormalForms](NormalForms.lean) lists the possible final operations and predecessor relation. The [reduction for arbitrary positive targets](../../Proofs/Expressions/Real/ThreeFoursReduction/README.md) proves the three equivalences.

## How the exclusions share a proof

A product or quotient can cancel an irrational sum. [`Cancel.to_digits`](AlignedSums.lean) raises all three one-four inputs to their first common rational power and keeps their witnesses. The [91 proof](../../Proofs/Expressions/Real/MinimumFor91/Sharp.lean) uses those witnesses directly. For the [infinite family](../../Proofs/Expressions/Real/ThreeFoursGaps/Separation.lean), `Cancel.to_entries` classifies the very same values by their possible factorial and derangement inputs.

For addition, [`written_quad`](Cancellation.lean) turns a possible irrational split into conditions on the target or on two coordinates obtained by squaring. Each proof supplies its own residue obstruction. [`A₂.arithmetic`](Translation.lean) then handles all five ordered arithmetic cases, including subtraction and both quotients.

## Additional geometric results

- [ValuationRays](ValuationRays.lean) describes the exact set of triples of prime exponents at 199, 59 and 2 for positive rational one-four values. It is a union of vertical lattice rays. Every point has an integer witness. The same three coordinates do not determine the coordinates of a sum.
- [DepthGeometry](DepthGeometry.lean) recovers both root depths from a fixed scaling equation under the target test and nonunit hypotheses. It exhibits a collision at the unit.
- [Profile](Profile.lean) proves a common direction identity and a bound on the difference of slopes for the multiplicative cases.
