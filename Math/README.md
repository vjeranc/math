# Reusable mathematics

Import [`Math`](../Math.lean) for the library alone. Individual modules keep prerequisites smaller. Everything in this directory builds from Lean and Mathlib independently of [Proofs](../README.md#proof-index) and [OpenProblems](../README.md#open-problems).

| Library | Objects and lemmas |
|---|---|
| [Shared](Shared/README.md) | Attainable costs, graded expression trees, halfway tests, derangements, factorial ratios and valuation projections |
| [Natural expressions](Shared/NaturalExpressions/README.md) | Priced literals, substitution, finite cost summaries, Pareto frontiers and specialization |
| [Knuth](Knuth/README.md) | Reachability, integer square roots and phase-counting tools |
| [Collatz](Collatz/README.md) | Integer walks, a signed staircase certificate, conversions and step counts |
| [Ordered forests](Forests/README.md) | Tree involutions, primitive reduction, symmetric lifts, the A-orbit and composition families |
| [Digits](Digits/README.md) | Restricted alphabets, reinterpreting a tree and repricing its leaves |
| [Rational expressions](RationalExpressions/README.md) | Height bounds, spectra, first gaps, consecutive inputs and sharp products of differences |
| [Three fours](ThreeFours/README.md) | Real and rational grammar, root depths, residue checks, growth estimates and cancellation |
| [Real reductions](ThreeFours/README.md#normal-forms) | Rational projection and forms of the final operation |
| [Decimal digits](Decimal/README.md) | Inventories of freely chosen digits and the shape of two-digit expressions |
| [Four-count bounds](FourCountBounds/README.md) | Constructive coverage, certificate checks, exact cost tables and observations |

## Examples of reuse

The [factorial bound](Shared/FactorialBounds.lean) compares a product of consecutive integers with a power of its starting point. [Knuth from four](../Proofs/Knuth/FromFour/Factorial.lean) uses it to estimate factorial growth. The proofs of [infinitely many gaps](ThreeFours/Cancellation.lean) and [the minimum for 91](../Proofs/Expressions/Real/MinimumFor91/SharedRadicalGrowth.lean) use it to separate possible inputs to a factorial.

For a target, take the set of costs at which it is attainable. [Minima](Shared/Minima.lean) gives two directions of reasoning. A lower bound in a larger grammar applies to every restriction. If the restriction retains an optimal witness, its minimum stays the same.

[Realization](Shared/NaturalExpressions/Realization.lean) interprets natural expression trees in the real grammar when the leaf charges are respected. [Interpretations](Digits/Interpretations.lean) applies that result to digit sets. The [comparison for 91](../Proofs/Expressions/CompareGrammars91/README.md) shows why the converse can fail.
