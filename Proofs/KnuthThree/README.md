# Starting with 3

**Every positive integer is reachable from 3 by factorial and integer square root.** The [statement](Statement.lean) uses the [step relation](../../Math/Knuth/Starts.lean). The [proof](Proof.lean) establishes `OMA.S_oeis_a139003.main` and `Proofs.KnuthThree.proof`.

It suffices to reach 4 and apply the [theorem from 4](../KnuthFour/README.md). Each row below takes one factorial, then the indicated number of integer square roots.

| Start | Integer square roots after the factorial | Result |
|---|---:|---:|
| 3 | 0 | 6 |
| 6 | 2 | 5 |
| 5 | 0 | 120 |
| 120 | 7 | 35 |
| 35 | 6 | 4 |

For a step from m to n with k square roots, [`block`](../../Math/Knuth/Starts.lean) checks that m! lies between n raised to 2ᵏ, inclusive, and (n + 1) raised to 2ᵏ, exclusive. Lean verifies these integer inequalities directly.

Run `lake build Proofs.KnuthThree.Proof` from the repository root. The [classification of all starts](../KnuthUniversal/README.md) builds on these paths.

Sudharsan Rajendiran formalized the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a139003.lean). The route from 3 follows the example in [OEIS A139003](https://oeis.org/A139003). See the upstream [license](../../Math/Collatz/LICENSE) and [notice](../../Math/Collatz/NOTICE).
