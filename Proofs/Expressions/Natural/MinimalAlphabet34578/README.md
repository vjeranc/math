# Why 3, 4, 5, 7 and 8 are the unique smallest alphabet

**These five digits suffice to preserve the minimum length for every natural number.** Every alphabet with this property must contain all five. The digits can repeat. The alphabet is a set, so their order has no significance.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Natural expression rules](../../../../Math/Digits/README.md)

## Replacing five digits for free

This project asks what happens when we restrict the ten decimal digits while keeping addition, multiplication, natural powers, factorial and derangement `D`. The cost of an expression is the number of digit occurrences. Each omitted digit has a replacement costing exactly one.

```math
3 \xrightarrow{D} 2 \xrightarrow{D} 1 \xrightarrow{D} 0,
\qquad 3! = 6, \qquad D(4) = 9.
```

[Leaf substitution](../../../../Math/Shared/NaturalExpressions/Leaves.lean) therefore preserves the value and cost of **any** expression. For example, any occurrence of 9 can become `D(4)` even inside a power.

Conversely, test the five targets 3, 4, 5, 7 and 8. Each costs one with all digits available. A one-occurrence expression cannot have a binary operation. Its final unary operation cannot produce any of the five targets either. The factorial outputs below 9 are 1, 2 and 6, and the derangement outputs below 9 are 0, 1 and 2. Each target must therefore be available as a literal.

`Proofs.Expressions.Natural.MinimalAlphabet34578.proof` classifies the alphabets. `preserves_all_costs_iff` shows they even preserve the full set of attainable lengths. Run `lake build Proofs.Expressions.Natural.MinimalAlphabet34578.Proof`.

Compare [reaching every target](../AlphabetCoverage/README.md) and [a single target that forces five distinct digits](../FiveDistinctDigits8567/README.md).
