# A109732 · Generation of all positive odd integers

Start with 1. From $m$ generate $2m+1$, and from $3m$ generate $m$. Every positive odd integer belongs to the closure of these two rules.

[Statement](Statement.lean) · [Proof](Proof.lean) · [OEIS A109732](https://oeis.org/A109732)

Write $m=2n-1$. In these coordinates the reversed moves on $n$ are halving when even and $n\mapsto3n-1$ at every input. `InverseCollatz.a109732` uses the positive half of the [signed staircase](../../Math/Shared/CollatzStaircase.lean) to reduce any positive $n$ to 1. [`generate`](../../Math/Collatz/Inverse.lean) reads that reduction backwards, yielding `all_odd`.

Lean formalizes the closure. In the least-unused enumeration an eligible value can wait only for the finitely many smaller values.

Run `lake build Proofs.A109732.Proof` to check `Proofs.A109732.proof`.

Adapted from [@vjeranc’s proof](https://github.com/lefttosolve2/open-math-agents/pull/368316). See the [license](../../Math/Collatz/LICENSE) and [notice](../../Math/Collatz/NOTICE).
