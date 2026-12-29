# Completed proofs

Choose a family to see how its proofs fit together. The [full index](../README.md#proof-index) links directly to individual results.

| Family | Lean import | Questions |
|---|---|---|
| [Knuth](Knuth/README.md) | [`Proofs.Knuth`](Knuth.lean) | Which starting numbers reach every positive integer? |
| [Collatz](Collatz/README.md) | [`Proofs.Collatz`](Collatz.lean) | Which paths exist under relaxed rules? What can we count along an ordinary path? |
| [Arithmetic expressions](Expressions/README.md) | [`Proofs.Expressions`](Expressions.lean) | What can we make with [natural](Expressions/Natural/README.md), [rational](Expressions/Rational/README.md) or [real](Expressions/Real/README.md) intermediate values? |

To read a result without loading the proof, import its statement alone.

```lean
import Proofs.Expressions.Real.MinimumFor91.Statement

#print Proofs.Expressions.Real.MinimumFor91.Statement
```

Replace the final `Statement` in the import with `Proof` to obtain the theorem `Proofs.Expressions.Real.MinimumFor91.proof`. Each result directory also has a guide explaining the statement and argument. The [external proof export](../Exports/README.md) is used by six real-expression proofs and the [comparison for 91](Expressions/CompareGrammars91/README.md).

The [reusable library](../Math/README.md) and [open problems](../README.md#open-problems) have separate imports.

## Directory layout

A group has a guide and a Lean file next to the directory. For example, [`Expressions.lean`](Expressions.lean) imports the three branches and the comparison. A result has its own `Statement.lean`, `Proof.lean` and `README.md`. Its statement and proof use the directory path as their namespace.

The [check script](../check.sh) follows the groups recursively. It checks that each index imports exactly its children and stops at individual results, so proof-specific helpers can have their own subdirectories.
