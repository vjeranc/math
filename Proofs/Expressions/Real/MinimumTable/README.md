# Minimum number of fours for 2,944 targets

[Statement](Statement.lean) · [Proof](Proof.lean)

The [three-fours puzzle](../../../../Math/ThreeFours/History.md) fixes a budget. This table varies the budget and asks for the least number of fours needed by each target.

[`Batch.exactThreeList`](BatchMinima.lean) proves that 2,763 distinct targets through 2,000,000 have minimum **exactly three**. [Expressions](../../../../Math/FourCountBounds/BatchUpper.lean) give the upper bounds. [`Tested.exclude`](../../../../Math/FourCountBounds/BatchLogic.lean) rules out two fours in the full real grammar using the [three-fours reduction](Certified.lean) and finite residue checks.

[`Batch.Lookup`](Proof.lean) contains a partial table. Its `count` and `domain` theorems identify 2,944 distinct targets with nonzero entries. Use `minimum_of_mem_targets` to obtain the exact minimum from a proof of list membership. The theorem `sound` gives the same conclusion from a nonzero entry. These include zero and 11 positive targets at cost one, 168 at cost two, the 2,763 at cost three and [91](../MinimumFor91/Result.lean) at cost four. A zero **entry** means the table has no answer.

```lean
import Proofs.Expressions.Real.MinimumTable.Proof
open ThreeFours.Batch.Lookup

#eval read index 14   -- 3
#eval read index 91   -- 4
#eval read index 101  -- 0 (unknown)
```

[Additional witnesses](../../../../Math/FourCountBounds/Examples.lean) give four fours for 101 and 113 and five fours for 878, 881, 893, 917, 943, 946 and 947. Their exact minima remain unsettled here.

The [shared lookup code](../../../../Math/FourCountBounds/Lookup.lean) defines table reads, insertion and soundness. The exclusions of two-four expressions build independently of the 91 proof. The final table imports [the minimum for 91](../MinimumFor91/README.md) for its cost-four entry.

After the [external proof setup](../../../../README.md#checking-the-proofs), run `lake build Proofs.Expressions.Real.MinimumTable.Proof`.
