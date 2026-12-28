# A125731 · Minimum relaxed path length from 1

A positive target $n$ has a nonnegative minimum step count exactly when $3\nmid n$. Multiples of 3 receive the value $-1$.

[Statement](Statement.lean) · [Proof](Proof.lean) · [OEIS A125731](https://oeis.org/A125731)

The [path library](../../Math/Collatz/Steps.lean) defines `layer k` as all values reached from 1 in exactly $k$ moves. If a target appears in any layer, `steps` takes the least such index.

`RelaxedCollatz.from_one_iff` proves both directions. The operation $3x+1$ always returns a value congruent to 1 modulo 3, and halving preserves coprimality to 3. The [relaxed reachability theorem](../RelaxedCollatz/Proof.lean) supplies a path to every remaining positive target. The two cases give `a125731` and `unreachable`.

Run `lake build Proofs.A125731.Proof` to check `Proofs.A125731.proof`.

Adapted from [@vjeranc’s proof](https://github.com/lefttosolve2/open-math-agents/pull/368327) and @PieLord757’s statement. See the [license](../../Math/Collatz/LICENSE) and [notice](../../Math/Collatz/NOTICE).
