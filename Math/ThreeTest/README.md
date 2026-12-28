# Normal forms for real expressions

Import [`Math.ThreeTest`](../ThreeTest.lean) for the library in the namespace `ThreeFours.ThreeTest`. See [the exact reduction for arbitrary positive targets](../../Proofs/ThreeFoursReduction/README.md) for the three equivalences.

- [ThreeForms](ThreeForms.lean) defines the rational projection, possible final operations, and predecessor relation for factorials and derangements.
- [RealReduction](RealReduction.lean) follows a pair of operands through square roots and separates rational splits from irrational cancellations. `Inner.toPair` and `Layer.toFace` relate these definitions to the [coarser two-four descriptions](../ThreeFours/Family.lean).
