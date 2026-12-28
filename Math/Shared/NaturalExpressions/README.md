# Natural expressions with arbitrary literals and prices

Import [`Math.Shared.NaturalExpressions`](../NaturalExpressions.lean) or just the module needed. The [digit results](../../Digits/README.md) specialize this library.

| Module | What can be reused |
|---|---|
| [Tree](Tree.lean) | A relation L assigns a charge k to a literal x. `Tree L k` tracks total charge. `run id` evaluates exactly and `costs` collects attainable charges for a target. |
| [Leaves](Leaves.lean) | Collect literals and replace each leaf by an expression with the same value and charge. |
| [Increasing](Increasing.lean) | Minima and at-most budgets are preserved by handling free conversions on leaves up to 3, then using only operations that strictly increase the value. |
| [Support](Support.lean) | A literal below 4 generates every natural number. Conversely, producing a value below 4 requires such a literal. Both statements allow arbitrary literal prices. |
| [Alphabet](Alphabet.lean) | If the smallest literal is s ≥ 4, the reachable values are the nonempty sums of literals and D(s). |
| [Grammar](Grammar.lean), [Tail](Tail.lean), [Operations](Operations.lean), [Classification](Classification.lean) | Classify summaries of natural values preserved by addition and test compatibility with other operations. |
| [Truncate](Truncate.lean), [Sharp](Sharp.lean) | For a target n, cap every value at max(4, n + 1) without changing the attainable costs. This gives the least state count among summaries compatible with addition and derangement that recognize equality to n. |
| [Frontier](Frontier.lean) | For a fixed finite alphabet, a finite Pareto frontier of literal counts suffices for all nonnegative integer prices. |
| [Specialize](Specialize.lean) | For a polynomial given by a constant-free sum and product formula of optimal length k, let each literal be at least s ≥ 4 and the evaluated target be below D(s). Exactly the assignments where a shorter polynomial agrees can improve on k. The set of candidate polynomials is finite. |
