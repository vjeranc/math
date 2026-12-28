# The first gap is 91

In the [real four puzzle](../ThreeFoursNonUniversal/README.md#rules), a positive integer through 100 is writable with exactly three fours if and only if it differs from 91. Thus 91 is the first positive gap.

The two directions have separate dependencies. [Coverage](Coverage.lean) provides the 99 witnesses in a [rational grammar](../../Math/ThreeFours/Rational.lean) that embeds into the real one. To exclude 91, [Proof](Proof.lean) invokes the [unrestricted lower bound](../NinetyOne/README.md).

[Statement](Statement.lean) · [Proof](Proof.lean)

For the witnesses alone run `lake build Proofs.FirstHundred.Coverage`. For the full result run `lake build Proofs.FirstHundred.Proof` after the [external proof setup](../../README.md#checking-the-proofs).
