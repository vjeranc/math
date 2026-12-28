# Cost bounds for expression trees

Import [`Math.Shared.Trees`](../Trees.lean) or any one module. Run `lake build Math.Shared.Trees` from the repository root.

## The halfway test

[`Center.test_iff`](Center.lean) characterizes when every construction of a target costs at least B. Use any threshold r with r < B ≤ 2r. For example, to prove a minimum of five given a five-leaf witness, choose r = 3.

1. Work forward from literals with [`Graded.Build`](../Graded.lean), keeping constructions of cost below r.
2. Work backward from a demand of B at each target. Reverse unary steps freely. At a binary step, subtract the cost of a known sibling and continue if the remaining demand exceeds r.
3. Check each demand against literal costs and sums of costs of two known children.

These checks suffice because two children costing at least r already pay for the target. The sets at each cost may still be infinite. [`Center.Checks.centered`](Center.lean) constructs a legal lower bound on every label. `Center.Centered.nearest` and `Center.Centered.unique` show why it is canonical. At every label it is as close to r as any legal bound meeting all target demands.

## Other reusable results

- [`TreeCost.valid_iff_intervals`](Separators.lean) tests whether labels may be merged at a cut. Each merged class must share an admissible price across all targets with bounded demands. `forced_apart` exhibits the obstruction when a cheap subtree and a cheap context would violate a bound.
- [`FourCost.two_alignments`](Carry.lean) shows that x bⁱ + y bʲ = z has at most two integer exponent pairs for b ≥ 2 and x, y > 0. Both occur for 1 + 3 × 2 = 4 + 3 = 7. The same file proves that a sum and product together determine the unordered inputs over an integral domain.
- [`TreeCost.any_shape`](GeodesicTrees.lean) gives an exact cost rule in a metric space with the segment property. With one move of length at most r ≥ 0 per leaf, every n-leaf binary tree connects two points exactly when their distance is at most nr.
