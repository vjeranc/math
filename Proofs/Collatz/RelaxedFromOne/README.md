# Which targets can 1 reach under the relaxed Collatz rules?

**Exactly the positive integers coprime to 3.** A move sends x to 3x + 1, or to x/2 when x is even.

David Applegate and N. J. A. Sloane introduced [OEIS A125731](https://oeis.org/A125731) on February 2, 2007. It records the shortest path length from 1, with −1 for unreachable targets. They conjectured that every positive nonmultiple of 3 has a nonnegative entry. The [reverse question](../RelaxedToOne/README.md) concerns paths ending at 1.

[Statement](Statement.lean) · [Proof](Proof.lean) · [@PieLord757’s formulation](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a125731.lean)

```lean
import Proofs.Collatz.RelaxedFromOne.Proof
#check RelaxedCollatz.from_one_iff
#check RelaxedCollatz.steps_nonneg_of_three_not_dvd
```

The move 3x + 1 always returns a value congruent to 1 modulo 3, and halving preserves coprimality to 3. Conversely, [`RelaxedCollatz.reach`](../RelaxedToOne/Proof.lean) gives a path to each positive target coprime to 3. The [path library](../../../Math/Collatz/Steps.lean) defines `layer k` as all values reached from 1 in exactly k moves. The first layer containing a target gives its minimum. The proof classifies which minima exist without computing their individual values.

Run `lake build Proofs.Collatz.RelaxedFromOne.Proof` to check `Proofs.Collatz.RelaxedFromOne.proof`. Adapted from [@vjeranc’s December 25, 2026 submission](https://github.com/lefttosolve2/open-math-agents/pull/368327). See the upstream [license](../../../Math/Collatz/LICENSE) and [notice](../../../Math/Collatz/NOTICE).
