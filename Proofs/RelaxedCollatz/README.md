# Relaxed Collatz

Every positive integer reaches 1 by some finite sequence of legal moves. You may apply $x\mapsto3x+1$ at any input. When $x$ is even, you may also halve it. The choice at even inputs is essential. The usual Collatz conjecture remains open here.

[Statement](Statement.lean) · [Proof](Proof.lean) · [MathOverflow 216358](https://mathoverflow.net/questions/216358/relaxed-collatz-3x1-conjecture)

`RelaxedCollatz.reach` proves more. Any positive start can reach any positive target coprime to 3. Apply [`Stair.join`](../../Math/Shared/CollatzStaircase.lean) to the negated endpoints and negate every step back. The target 1 gives `reach_one`.

`via_interval` gives a second proof using a single box of the same certificate. For $a\ge250$, `near_double` reaches every $b\equiv1\pmod3$ in $[1.99a,2.01a]$. A prefix of triple steps and a suffix of halvings bring the general problem into this interval.

Run `lake build Proofs.RelaxedCollatz.Proof` to check `Proofs.RelaxedCollatz.proof`. The finite staircase check may take several minutes on a clean build.

Adapted from [@vjeranc’s proof](https://github.com/lefttosolve2/open-math-agents/pull/368327). See the [common argument](../../Math/Collatz/README.md), [license](../../Math/Collatz/LICENSE) and [notice](../../Math/Collatz/NOTICE).
