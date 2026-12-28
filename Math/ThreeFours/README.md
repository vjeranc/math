# Single-four values, radicals and separations

[`Math.ThreeFours`](../ThreeFours.lean) builds on the [real grammar](../Shared/RealFours.lean). It supplies the common machinery for the [infinite family](../../Proofs/ThreeFoursNonUniversal/README.md), [91](../../Proofs/NinetyOne/README.md) and [arbitrary-target reductions](../../Proofs/ThreeFoursReduction/README.md).

[The history of three and four fours](History.md) traces the printed problems from Whitworth and Turton to Ball, Eckenstein and OEIS A242465. The [export index](../../Exports/README.md) lists the results that use Schanuel.

## Results

| Result | Import | Theorem in `ThreeFours` |
|---|---|---|
| [Infinitely many gaps](../../Proofs/ThreeFoursNonUniversal/README.md) | `Proofs.ThreeFoursNonUniversal.Proof` | `infinitely_many_missing` |
| [Lower bound for 91](../../Proofs/NinetyOne/README.md) | `Proofs.NinetyOne.Proof` | `NinetyOne.not_writable_with_three_fours` |
| [Minimum for 91](../../Proofs/NinetyOne/README.md) | `Proofs.NinetyOne.Proof` | `NinetyOne.minimum_fours_eq_four` |
| [First positive gap](../../Proofs/FirstHundred/README.md) | `Proofs.FirstHundred.Proof` | `NinetyOne.least_positive_gap_for_three_fours` |
| [Arbitrary target](../../Proofs/ThreeFoursReduction/README.md) | `Proofs.ThreeFoursReduction.Proof` | `writes_three_iff_normal_form` |
| [Certified minima](../../Proofs/MinimumTable/README.md) | `Proofs.MinimumTable.Proof` | `Batch.Lookup.minimum_of_mem_targets` |

## Reusable lemmas

| Module | What to import it for |
|---|---|
| [Unary](Unary.lean), [Radicals](Radicals.lean) | The structure of a single digit, iterated roots and rational powers |
| [Rational](Rational.lean) | Rational witnesses and their interpretation as real expressions |
| [Family](Family.lean) | Two-four expressions, target tests and the Chinese remainder construction |
| [Residues](Residues.lean) | Finite residue certificates and possible rational exponents |
| [Cancellation](Cancellation.lean), [PowerAxes](PowerAxes.lean) | Lifting rational splits and handling cancellation of shared radicals |
| [Growth](Growth.lean), [Exclusion](Exclusion.lean) | Factorial growth, logarithmic gaps and the possible root depths of derangements |
| [SingleDigit](SingleDigit.lean) | Valuations along iterated pairs of derangements. Both the [table checker](../FourBounds/BatchCore.lean) and [91](../../Proofs/NinetyOne/Ray.lean) use these lemmas. |

## Additional geometric results

- [ValuationRays](ValuationRays.lean) describes the exact set of triples of prime exponents at 199, 59 and 2 for positive rational one-four values. It is a union of vertical lattice rays. Every point has an integer witness. The same three coordinates do not determine the coordinates of a sum.
- [DepthGeometry](DepthGeometry.lean) recovers both root depths from a fixed scaling equation under the target test and nonunit hypotheses. It exhibits a collision at the unit.
- [Profile](Profile.lean) proves a common direction identity and a bound on the difference of slopes for the multiplicative cases.
