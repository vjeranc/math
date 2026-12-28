# Knuth’s factorial and square root problem

Donald E. Knuth asked how far a single 4 can go using factorials, square roots and floors in [*Representing Numbers Using Only One 4*](https://doi.org/10.1080/0025570X.1964.11975546), *Mathematics Magazine* 37 (1964), 308–310. On April 9, 2008, M. F. Hasler recorded the minimum operation counts for starts [4](https://oeis.org/A139004) and [3](https://oeis.org/A139003), counting an integer square root as one operation.

The proofs here establish which starts reach every positive integer. The lengths of shortest expressions are a separate question.

| Result | Import | Theorem |
|---|---|---|
| [One 4 with real square roots and floors](../../Proofs/Knuth/FromFour/README.md) | `Proofs.Knuth.FromFour.Proof` | `Knuth.reachable_from_four` |
| [One 4 with integer square roots](../../Proofs/Knuth/FromFour/README.md) | `Proofs.Knuth.FromFour.Proof` | `Knuth.integer_universal` |
| [One 3 with integer square roots](../../Proofs/Knuth/FromThree/README.md) | `Proofs.Knuth.FromThree.Proof` | `Knuth.reachable_from_three` |
| [All starting values](../../Proofs/Knuth/UniversalStarts/README.md) | `Proofs.Knuth.UniversalStarts.Proof` | `Knuth.universal_start_iff` |

## Reusable lemmas

Import [`Math.Knuth`](../Knuth.lean) for the library alone. The key rounding identity for nonnegative x explains why the integer variant has exactly the same natural targets as the real one.

```math
\left\lfloor \sqrt{\lfloor x\rfloor}\right\rfloor
= \left\lfloor\sqrt{x}\right\rfloor .
```

| Module | Main use |
|---|---|
| [Reachable](Reachable.lean) | The real operation rules. `OneFour.root_eq_iff` characterizes repeated integer square roots by bounds between consecutive powers. Both `reach_band` and `block` use this test. |
| [Integer](Integer.lean) | `Knuth.integer_iff` identifies the same natural targets under the real rules and integer rules. |
| [Starts](Starts.lean) | `Step`, `block` and `from_four` give paths starting at arbitrary natural numbers and convert integer reachability from 4 to a path. |
| [Progressions](Progressions.lean) | Monochromatic arithmetic progressions with lower bounds and divisibility constraints. |
| [Dyadic cells](DyadicCells.lean) | Cell indices, widths and binary tails. `Knuth.cell_eq_of_mod_eq` recovers nearby cells from their residues. |
| [Binary exponential](BinaryExponential.lean) | Bounds for changes in $2^x$ and its inverse, used in the phase count and prefix decoding. |
| [Grid](Grid.lean) and [Cover](Cover.lean) | Bounds for dyadic cells and variable-length covers of invariant sets. |
| [Dynamics](Dynamics.lean) | `Knuth.no_sparse_walk` excludes sparse walks under separation and branching hypotheses. |
| [Decoder](Decoder.lean) and [Cost](Cost.lean) | Weighted counting and a compression inequality for a finite set and a family of decoding tests. |

The Left to Solve definitions are credited to [@lwcfr](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a242465.lean) and [Sudharsan Rajendiran](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a139003.lean). See the upstream [license](../Collatz/LICENSE) and [notice](../Collatz/NOTICE).
