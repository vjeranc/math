# Collatz path library

[`Math.Collatz`](../Collatz.lean) provides the natural-number definitions and lemmas used by the five proofs.

| Module | Reusable objects | Applications |
|---|---|---|
| [Relaxed](Relaxed.lean) | The relation allowing $3x+1$ at every input and halving at even inputs | [Relaxed Collatz](../../Proofs/RelaxedCollatz/README.md) |
| [Steps](Steps.lean) | Exact path lengths from 1, the minimum length and the sentinel $-1$ | [A125731](../../Proofs/A125731/README.md) |
| [Inverse](Inverse.lean) | The $3x-1$ relation, inductive reductions and their interpretation in odd coordinates | [A109732](../../Proofs/A109732/README.md) and [A261414](../../Proofs/A261414/README.md) |
| [HalvingCount](HalvingCount.lean) | Ordinary Collatz iterates, parity words and conversion between accelerated and ordinary step counts | [A166549](../../Proofs/A166549/README.md) |

## One certificate for both signs

[`Math.Shared.CollatzStaircase`](../Shared/CollatzStaircase.lean) is the common reachability argument. Its integer paths allow $x\mapsto3x-1$ and halving at even inputs. Positive paths give the inverse relation. Negating a negative path gives the relaxed relation.

1. `Stair.E` encodes a path by a weighted staircase. `Stair.E.path` recovers legal steps from an endpoint equation.
2. `Stair.staircase` proves by induction that each retained state has a representation. The Lean kernel checks the base range $20\le X\le2350$ and reductions to smaller offsets. A state records two ratios in intervals and residues modulo 32 and 81.
3. `Stair.ratios` supplies suitable powers of 3 and 2. `Stair.join` connects nonzero endpoints of the same sign when the target is coprime to 3.

The staircase adapts [@vjeranc’s A125731 proof](https://github.com/lefttosolve2/open-math-agents/blob/33c8b4987b77ccbe08b70c3e78415ac9d6fc7431/proofs/oeis-a125731.lean). The work credits Ho2ru and Harry-Jing for discussions of ordered power sums. The [license](LICENSE) and [notice](NOTICE) cover the adapted Left to Solve sources here, in the shared staircase and in the linked proof directories.
