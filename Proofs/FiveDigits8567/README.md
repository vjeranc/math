# A shortest expression for 8,567 needs five distinct digits

Under the [natural-number rules](../../Math/Digits/README.md), every shortest expression for 8,567 uses exactly five occurrences and five distinct digits. One witness is

```text
8567 = D(3!) × (4! + 7) + D(5) × 8
     =   265 × (24 + 7) +   44 × 8.
```

The [proof](Proof.lean) shows that a representation of cost at most five must contain one digit from each of {0, 1, 2, 3, 6}, {4, 9}, {5}, {7} and {8}. The [certificate checker](Cert.lean) uses possible values for one or two digits and exclusions for three to five. [Soundness](Sound.lean) shows that a successful check excludes every expression omitting the selected class. Lean verifies the tables for [3](Test3.lean), [4](Test4.lean), [5](Test5.lean), [7](Test7.lean) and [8](Test8.lean).

See the [statement](Statement.lean) and the [fixed-alphabet theorem](../MinimalAlphabet34578/README.md). Run `lake build Proofs.FiveDigits8567.Proof`.
