# Reaching 1 under the relaxed Collatz rules

**Every positive integer reaches 1 by some finite sequence of legal moves.** You may apply 3x + 1 at any input. When x is even, you may also halve it. The choice at even values is essential to the proof. Ordinary Collatz termination remains outside its scope.

David Applegate and N. J. A. Sloane recorded the minimum path lengths to 1 in [OEIS A127885](https://oeis.org/A127885) on February 4, 2007. Max Alekseyev asked the reachability question on [MathOverflow on September 3, 2015](https://mathoverflow.net/questions/216358/relaxed-collatz-3x1-conjecture), inspired by the discussion of [A109732](../OddGeneration/README.md). The result rules out −1 for every positive start in A127885.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Paths starting at 1](../RelaxedFromOne/README.md)

```lean
import Proofs.Collatz.RelaxedToOne.Proof
#check RelaxedCollatz.reach_one
#check RelaxedCollatz.reach
```

`reach` proves more. Any positive start can reach any positive target coprime to 3. Apply [`Stair.walk_of_same_sign`](../../../Math/Shared/CollatzStaircase.lean) to the negated endpoints and negate every step back. The target 1 gives `reach_one`.

`via_interval` gives a second proof using a single box of the same certificate. For a ≥ 250, `near_double` reaches every b between 1.99a and 2.01a that is congruent to 1 modulo 3. An initial run of triple steps and a final run of halvings bring the general problem into this interval.

Run `lake build Proofs.Collatz.RelaxedToOne.Proof` to check `Proofs.Collatz.RelaxedToOne.proof`. The [table construction](../../../Math/Shared/CollatzStaircase/README.md) shows how the proof selects a set of states closed under descent. The [common certificate](../../../Math/Collatz/README.md) adapts [@vjeranc’s proof for A125731](https://github.com/lefttosolve2/open-math-agents/pull/368327). See the upstream [license](../../../Math/Collatz/LICENSE) and [notice](../../../Math/Collatz/NOTICE).
