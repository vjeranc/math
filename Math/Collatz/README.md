# Relaxed Collatz paths and ordinary halving counts

Five proofs allow a choice of moves at even values. The sixth counts steps on the **ordinary** Collatz trajectory and assumes the trajectory reaches 1. None establishes termination of the ordinary map.

[Alf van der Poorten’s 2005 generation question](https://oeis.org/A109732) leads to a path problem with the move 3x − 1. David Applegate and N. J. A. Sloane recorded minimum path lengths for 3x + 1 in February 2007, both [from 1](https://oeis.org/A125731) and [to 1](https://oeis.org/A127885). In [September 2015](https://mathoverflow.net/questions/216358/relaxed-collatz-3x1-conjecture), Max Alekseyev explicitly asked whether every positive start has a relaxed path to 1.

## Results and imports

| Question | Import | Theorem |
|---|---|---|
| [Can every positive start reach 1 under the relaxed rules?](../../Proofs/Collatz/RelaxedToOne/README.md) | `Proofs.Collatz.RelaxedToOne.Proof` | `RelaxedCollatz.reach_one` |
| [Can the word stay strictly above its diagonal?](../../Proofs/Collatz/RationalDyck/README.md) | `Proofs.Collatz.RationalDyck.Proof` | `RelaxedCollatz.Dyck.reach` |
| [Which targets can 1 reach?](../../Proofs/Collatz/RelaxedFromOne/README.md) | `Proofs.Collatz.RelaxedFromOne.Proof` | `RelaxedCollatz.from_one_iff` |
| [Does the generation rule cover every positive odd integer?](../../Proofs/Collatz/OddGeneration/README.md) | `Proofs.Collatz.OddGeneration.Proof` | `InverseCollatz.all_odd` |
| [Does it cover every 2ⁿ + 1 for positive n?](../../Proofs/Collatz/PowersOfTwoPlusOne/README.md) | `Proofs.Collatz.PowersOfTwoPlusOne.Proof` | `InverseCollatz.power_plus_one` |
| [How many halvings precede the first 1?](../../Proofs/Collatz/HalvingCount/README.md) | `Proofs.Collatz.HalvingCount.Proof` | `HalvingCount.first_hit` |

Import [`Math.Collatz`](../Collatz.lean) for the reusable [relaxed relation](Relaxed.lean), [step counts](Steps.lean), [inverse moves](Inverse.lean) and [ordinary iterates](HalvingCount.lean).

## One certificate for both signs

[How Lean builds the table](../Shared/CollatzStaircase/README.md) walks through one discarded state and one retained state. Lean computes the 5,408 masks once and caches them in the compiled module. The [kernel checks](../Shared/CollatzStaircase/Checks.lean) verify the resulting table independently.

[`Math.Shared.CollatzStaircase`](../Shared/CollatzStaircase.lean) uses integer paths allowing 3x − 1 at every input and halving at even inputs. Positive paths give the inverse relation. Negating the values on a negative path changes the sign in the triple step and preserves halving.

```math
-\bigl(3(-x)-1\bigr)=3x+1,\qquad
-\frac{-x}{2}=\frac{x}{2}.
```

1. `Stair.E` encodes a path by a weighted staircase. `Stair.E.path` recovers legal steps from an endpoint equation.
2. `Stair.staircase` proves by induction that each retained state has a representation. The Lean kernel checks the base range from 20 through 2350 and the reductions to smaller offsets. A state records two ratios in intervals and residues modulo 32 and 81.
3. `Stair.ratios` supplies suitable powers of 3 and 2. `Stair.walk_of_same_sign` applies `Stair.join` with the verified table to connect nonzero endpoints of the same sign when the target is coprime to 3.

The [finite range checker](../Shared/FiniteRange.lean) also checks the potential estimates in the [ordinary halving count](../../Proofs/Collatz/HalvingCount/README.md). That proof uses its own trajectory bounds and does not depend on the staircase table.

The staircase adapts [@vjeranc’s A125731 proof](https://github.com/lefttosolve2/open-math-agents/blob/33c8b4987b77ccbe08b70c3e78415ac9d6fc7431/proofs/oeis-a125731.lean). The [December 25, 2026 submission](https://github.com/lefttosolve2/open-math-agents/pull/368327) credits [Ho2ru](https://lefttosolve.com/p/oeis-a125731/agent.txt) and [Harry-Jing](https://lefttosolve.com/p/oeis-a261414/agent.txt) for their work on ordered power sums. The [license](LICENSE) and [notice](NOTICE) cover the adapted Left to Solve sources here, in the shared staircase and finite range checker, and in the linked proof directories.
