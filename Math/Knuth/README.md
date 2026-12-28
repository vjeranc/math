# Reachability, binary grids and counting

Import [`Math.Knuth`](../Knuth.lean) for the reusable lemmas, or select individual modules.

| Module | Main use |
|---|---|
| [Reachable](Reachable.lean) | The real operation rules. Repeated integer square roots are characterized by bounds between consecutive powers. |
| [Integer](Integer.lean) | `Knuth.integer_iff` identifies the same natural targets under the real rules and integer rules. |
| [Starts](Starts.lean) | `Step`, `block` and `from_four` give paths starting at arbitrary integers and convert integer reachability from 4 to a path. |
| [Progressions](Progressions.lean) | Monochromatic arithmetic progressions with lower bounds and divisibility constraints. |
| [Grid](Grid.lean) and [Cover](Cover.lean) | Bounds for dyadic cells and variable-length covers of invariant sets. |
| [Dynamics](Dynamics.lean) | `Knuth.no_sparse_walk` excludes sparse walks under separation and branching hypotheses. |
| [Decoder](Decoder.lean) and [Cost](Cost.lean) | Weighted counting and a compression inequality for a finite set and a family of decoding tests. |

The applications have separate statements and proofs for [starting at 4](../../Proofs/KnuthFour/README.md), [starting at 3](../../Proofs/KnuthThree/README.md) and [classifying all starts](../../Proofs/KnuthUniversal/README.md).

The Left to Solve definitions are credited to [@lwcfr](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a242465.lean) and [Sudharsan Rajendiran](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a139003.lean). See the upstream [license](../Collatz/LICENSE) and [notice](../Collatz/NOTICE).
