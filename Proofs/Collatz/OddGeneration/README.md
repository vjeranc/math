# Van der Poorten’s question about generating odd integers

Start with 1. From m generate 2m + 1, and from 3m generate m. **These rules generate every positive odd integer.**

N. J. A. Sloane recorded [OEIS A109732](https://oeis.org/A109732) on August 10, 2005 after a Number Theory List post by Alf van der Poorten. The sequence repeatedly takes the least unused eligible value. On August 28, 2015, Max Alekseyev [explained the equivalent path problem](https://oeis.org/A109732/internal) with a 3x − 1 move.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Upstream formulation](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a109732.lean)

```lean
import Proofs.Collatz.OddGeneration.Proof
#check InverseCollatz.reaches_one
#check InverseCollatz.all_odd
```

Write m = 2n − 1. In these coordinates the reversed moves on n are halving when even and applying 3n − 1 at every input. The positive half of the [signed staircase](../../../Math/Shared/CollatzStaircase.lean) reduces any positive n to 1 using the same [table](../../../Math/Shared/CollatzStaircase/README.md) as relaxed Collatz. [`generate`](../../../Math/Collatz/Inverse.lean) reads that reduction backwards.

Lean proves membership in the closure. To pass to the enumeration, observe that an eligible value stays eligible and can wait only for the finitely many smaller values. Induction over a generation path then gives eventual appearance.

Run `lake build Proofs.Collatz.OddGeneration.Proof` to check `Proofs.Collatz.OddGeneration.proof`. Adapted from [@vjeranc’s December 25, 2026 submission](https://github.com/lefttosolve2/open-math-agents/pull/368316). See the upstream [license](../../../Math/Collatz/LICENSE) and [notice](../../../Math/Collatz/NOTICE).
