# Reaching every positive integer from 3

**Factorial and integer square root suffice when the starting value is 3.** M. F. Hasler proposed this variant in [OEIS A139003](https://oeis.org/A139003) on April 9, 2008, alongside the [version from 4](https://oeis.org/A139004) based on [Knuth’s 1964 problem](https://doi.org/10.1080/0025570X.1964.11975546).

[Statement](Statement.lean) · [Proof](Proof.lean) · [@vjeranc’s December 25, 2026 submission](https://github.com/lefttosolve2/open-math-agents/pull/364913)

```lean
import Proofs.Knuth.FromThree.Proof
#check OMA.S_oeis_a139003.three_to_four
#check Knuth.reachable_from_three
```

## The path from 3 to 4

The example in A139003 gives a path of 20 operations. Each row starts with one factorial and then takes the indicated number of integer square roots.

| Start | Integer square roots | Result |
|---:|---:|---:|
| 3 | 0 | 6 |
| 6 | 2 | 5 |
| 5 | 0 | 120 |
| 120 | 7 | 35 |
| 35 | 6 | 4 |

For a row with input m, output n and k square roots, the [`block` lemma](../../../Math/Knuth/Starts.lean) reduces verification to integer inequalities.

```math
n^{2^k}\le m! < (n+1)^{2^k}.
```

The [classification of starting values](../UniversalStarts/README.md) reuses the paths `three_to_four`, `five_to_four` and `six_to_four` from this construction. The [theorem from 4](../FromFour/README.md) completes every path. Lean checks the displayed construction and reachability. Establishing that 20 is minimal would require a separate lower bound.

Run `lake build Proofs.Knuth.FromThree.Proof` to check `Proofs.Knuth.FromThree.proof`. The original theorem `OMA.S_oeis_a139003.main` uses [Sudharsan Rajendiran’s formulation](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a139003.lean). The [A139003 discussion](https://lefttosolve.com/p/oeis-a139003/agent.txt) includes wzwzwz9394’s observation about the zero-entropy case of the phase argument. See the upstream [license](../../../Math/Collatz/LICENSE) and [notice](../../../Math/Collatz/NOTICE).
