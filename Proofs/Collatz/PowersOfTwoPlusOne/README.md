# Generating every power of two plus one

**For every positive n, the number 2ⁿ + 1 belongs to the generation closure of [A109732](../OddGeneration/README.md).**

On August 25, 2015, N. J. A. Sloane introduced [OEIS A261414](https://oeis.org/A261414) to record the positions where these numbers occur. For example, 17 occurs in position 38. The entry assumes van der Poorten’s conjecture that every odd number appears. This proof supplies the membership result behind that assumption. It leaves computation of the positions separate.

[Statement](Statement.lean) · [Proof](Proof.lean) · [@eltociear’s formulation](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a261414.lean)

```lean
import Proofs.Collatz.PowersOfTwoPlusOne.Proof
#check InverseCollatz.reduces_to_one
#check InverseCollatz.power_plus_one
```

[`ReachesOne.reduces`](../../../Math/Collatz/Inverse.lean) converts a finite path into an inductive reduction. An input reduces if it equals 1, if it is even and its half reduces, or if its image under 3x − 1 reduces. The [odd-number theorem](../OddGeneration/Proof.lean) then applies because 2ⁿ + 1 is odd for n ≥ 1.

Run `lake build Proofs.Collatz.PowersOfTwoPlusOne.Proof` to check `Proofs.Collatz.PowersOfTwoPlusOne.proof`. Adapted from [@vjeranc’s December 25, 2026 submission](https://github.com/lefttosolve2/open-math-agents/pull/369115). See the upstream [license](../../../Math/Collatz/LICENSE) and [notice](../../../Math/Collatz/NOTICE).
