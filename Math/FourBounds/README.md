# Coverage and minimum costs in the real four grammar

[ThreeFours.Writes](../Shared/RealFours.lean) counts every occurrence of 4. Signs, square roots, factorials and derangements cost no additional fours where defined. The arithmetic operations and real powers charge for both operands. Multiplying by the one-four expression $D(\sqrt{4})=1$ allows [padding](Circuit.lean) to any larger cost.

## Guaranteed coverage

For every natural number $t$, each row gives a cost sufficient for **every** integer from zero through the stated endpoint. Negation gives the negative integers at the same cost.

| Fours | Inclusive endpoint | Lean theorem in `ThreeFours.Tape` |
|---|---|---|
| $4+4t$ | $871\cdot265^t+6$ | [`small_tower`](Universal.lean) |
| $9+6t$ | $114493\cdot133496^t+307128$ | [`six_step`](Universal.lean) |
| $363+6t$ | $2^{1021}\cdot362880^t+2^{1007}$ | [`Wide.wide_step`](Wide.lean) |

[`Complete.lift` and `tower`](Cover.lean) explain the recurrence. For each residue modulo $b$, choose a representative $z$ with $|z|\le D$ costing $k$ fours. If $|x|+D\le bs$, writing $x=bq+z$ gives $|q|\le s$. Starting from coverage through $s$, the new cost adds $k$ and the cost of $b$. [`Wide.signed`](Wide.lean) applies the last two bounds to signed targets with a specified budget.

## Certified minima

[`Batch.exactThreeList`](BatchMinima.lean) proves that 2,763 distinct targets through 2,000,000 have minimum **exactly three**. [Expressions](BatchUpper.lean) give the upper bounds. [`Tested.exclude`](BatchLogic.lean) rules out two fours in the full real grammar using the [three-fours reduction](../ThreeFours/Result.lean) and finite residue checks.

[`Batch.Lookup`](Lookup.lean) contains a partial table. Its `count` and `domain` theorems identify 2,944 distinct targets with nonzero entries. Its `sound` theorem proves that each such entry is the true minimum. These include zero and 11 positive targets at cost one, 168 at cost two, the 2,763 at cost three and [91](../NinetyOne/Result.lean) at cost four. A zero **entry** means the table has no answer.

```lean
import Math.FourBounds
open ThreeFours.Batch.Lookup

#eval read index 14   -- 3
#eval read index 91   -- 4
#eval read index 101  -- 0 (unknown)
```

[Additional witnesses](Examples.lean) give four fours for 101 and 113 and five fours for 878, 881, 893, 917, 943, 946 and 947. Their exact minima remain unsettled here.

## Limits of shortcuts

- [`Tape.prefix_collision`](Prefix.lean) gives arbitrarily large pairs with the same bit length, any fixed number of matching leading bits and the same residue modulo any fixed positive modulus. Their minima are one and two.
- [`Tape.read_all`](Limits.lean) shows that a bit-query certificate for a one-four input at least 265 must inspect every nonleading bit, even given the length.
- [`Contexts.no_finite_recognizer`](Contexts.lean) rules out a finite state summary that recognizes equality to a fixed target at least two while respecting addition of one and square root. [`Blocks.refine`](Blocks.lean) proves when grouping by partial tests and refining surviving groups preserves the result.

After [preparing the external proof](../../README.md#checking-the-proofs), run `lake build Math.FourBounds` from the repository root. The expression and residue certificates are Lean source files. Checking them requires no external solver.
