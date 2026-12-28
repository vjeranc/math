# Which digit sets reach every natural number?

A set of decimal digits reaches every natural number under the [natural expression rules](../../Math/Digits/README.md) exactly when it contains at least one of 0, 1, 2 or 3.

Each of those digits gives 1 by factorial or repeated derangement. Then D(1) = 0 and adding 1 repeatedly gives every natural number. Conversely, [`small_input`](Proof.lean) proves by induction that an expression evaluating below 4 must use a digit below 4.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Preserving every minimum](../MinimalAlphabet34578/README.md)

Run `lake build Proofs.DigitCoverage.Proof`.
