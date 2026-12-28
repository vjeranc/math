# Bounds and certificates for the four puzzle

[Import `Math.FourCountBounds`](../FourCountBounds.lean) for the tools used in the [coverage bounds](../../Proofs/Expressions/Real/IntervalCoverage/README.md), [limits on finite summaries](../../Proofs/Expressions/Real/FiniteSummaryLimits/README.md) and [minimum table](../../Proofs/Expressions/Real/MinimumTable/README.md).

- [Circuit](Circuit.lean) checks expressions. [Cover](Cover.lean) turns complete residue systems into coverage of intervals. [Values](Values.lean) constructs values for the interval proofs.
- [BatchUpper](BatchUpper.lean) and [Examples](Examples.lean) provide reusable witnesses. [BatchCore](BatchCore.lean) shares one-digit valuation bounds with the proof for 91.
- [MainTables](MainTables.lean) and [DivisionTables](DivisionTables.lean) certify the residue filters. [BatchLogic](BatchLogic.lean) proves their soundness given the transcendence hypothesis. [Certified](../../Proofs/Expressions/Real/MinimumTable/Certified.lean) supplies its checked proof.
- [Minimum](Minimum.lean) defines the least cost. [Lookup](Lookup.lean) preserves soundness when inserting certified costs into an array.
- [Prefix](Prefix.lean), [Contexts](Contexts.lean) and [Blocks](Blocks.lean) describe which distinctions between inputs survive an observation or a change of expression context.
