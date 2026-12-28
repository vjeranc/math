# Three and four fours with real intermediate values

[Import `Proofs.Expressions.Real`](../Real.lean) for the full group. The [rules](ThreeFoursGaps/README.md#rules) permit square roots and real powers. The [export index](../../../Exports/README.md) identifies which arguments use Schanuel. Every statement can be imported separately without it.

## Which numbers can three fours express?

- [Infinitely many gaps](ThreeFoursGaps/README.md) constructs arbitrarily large missing targets.
- [The minimum for 91](MinimumFor91/README.md) rules out three fours and gives a four-four expression. [The first gap](FirstGap91/README.md) combines that exclusion with constructions for every other positive integer through 100.
- [Reduction for a general target](ThreeFoursReduction/README.md) characterizes the possible final operations. The binary cases still involve unbounded real operands.

## Bounds and exact minima

[Interval coverage](IntervalCoverage/README.md) constructs expressions for whole ranges of targets. For example, four fours suffice for 101 and 113. An upper bound alone leaves the possibility of a shorter expression open.

[The minimum table](MinimumTable/README.md) pairs witnesses with lower bounds and uses the proof for 91 as its cost-four entry. The [limits on finite summaries](FiniteSummaryLimits/README.md) explain why even a fixed set of residues together with the bit length and leading bits can miss a difference in cost.

## Changing the rules

[Free choice of digits](FreeDigits284/README.md) gives an exact minimum of three for 284. [Comparing grammars for 91](../CompareGrammars91/README.md) combines the real minimum with [two natural-expression results](../Natural/README.md) to explain why the same target can cost three, four or six occurrences.
