# Arithmetic expressions

How many literal occurrences does a target require? To answer that question we have to specify both the allowed literals and the operations. For example, $7(4+D(4))=91$ uses just three digits when 7 is available. Here $D$ counts derangements. If every digit has to be a 4, the minimum depends on the operations.

| Question | Lean import |
|---|---|
| [Natural values](Natural/README.md) · Which digit sets preserve every minimum? What happens when prices vary? | [`Proofs.Expressions.Natural`](Natural.lean) |
| [Rational intermediate values](Rational/README.md) · Which integers can repeated or consecutive inputs make? When does the first gap stabilize? | [`Proofs.Expressions.Rational`](Rational.lean) |
| [Real intermediate values](Real/README.md) · Which targets can three fours express? Which costs can we certify? | [`Proofs.Expressions.Real`](Real.lean) |
| [Comparing grammars for 91](CompareGrammars91/README.md) · Why can the minimum be three, four or six? | [`Proofs.Expressions.CompareGrammars91.Proof`](CompareGrammars91/Proof.lean) |

[Import `Proofs.Expressions`](../Expressions.lean) for all three branches and the comparison of the natural and real grammars. Each branch can also be imported independently.

## How the proofs fit together

The [shared cost lemmas](../../Math/Shared/Minima.lean) compare two sets of attainable costs. A lower bound in the larger set holds in the smaller one. Equality of the minima follows if an optimal expression survives the restriction.

For 91, the [alphabet theorem](Natural/MinimalAlphabet34578/README.md) preserves the three-digit minimum when we keep only 3, 4, 5, 7 and 8. Restricting the real puzzle to natural operations on 4 behaves differently. The [four-four lower bound](Real/MinimumFor91/README.md) still holds, but the [price formula for 4 and 7](Natural/LiteralPrices91/README.md) raises it to six. Expanding the product and writing out all three derangements gives a matching expression with six fours.

```math
4\cdot4\cdot4+D(4)+D(4)+D(4)=91.
```

The [export index](../../Exports/README.md) tracks which proofs use Schanuel. Natural and rational results and all statements build without that export.
