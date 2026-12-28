# A261414 · Generating powers of two plus one

For every $n\ge1$, the odd integer $2^n+1$ belongs to the generation closure of [A109732](../A109732/README.md). This proves existence. The numerical positions in the enumeration are not computed here.

[Statement](Statement.lean) · [Proof](Proof.lean) · [OEIS A261414](https://oeis.org/A261414)

`InverseCollatz.a261414` expresses the reduction to 1 inductively. A number reduces if it equals 1, if it is even and its half reduces, or if its image under $x\mapsto3x-1$ reduces. [`ReachesOne.reduces`](../../Math/Collatz/Inverse.lean) converts the finite paths proved for A109732 into these derivations. The odd-number theorem then gives `power_plus_one` since $2^n+1=2\cdot2^{n-1}+1$.

Run `lake build Proofs.A261414.Proof` to check `Proofs.A261414.proof`.

Adapted from [@vjeranc’s proof](https://github.com/lefttosolve2/open-math-agents/pull/369115) and @eltociear’s inductive formulation. See the [license](../../Math/Collatz/LICENSE) and [notice](../../Math/Collatz/NOTICE).
