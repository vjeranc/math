# Five consecutive inputs · A071110

**Input** · 62, 63, 64, 65, 66

**Output** · 7, the smallest nonnegative integer you cannot make.

Use each number at most once with $+,-,\times,/$ and parentheses. For example, $(64-62)(66-63)=6$. The [worked example](../README.md) shows how to make every number below 7.

Koksal Karakus asked in [A071110](https://oeis.org/A071110) whether the answer stays 7 from 62 onward. **Yes, and 62 is the earliest possible permanent start.**

| Start | Inputs | First missing number |
|---:|---|---:|
| 30 | 30 through 34 | 7 |
| 31 | 31 through 35 | 22 |
| 61 | 61 through 65 | 10 |
| 62 and later | $x$ through $x+4$ | 7 |

The last start at which we can make 7 is 61.

```math
\frac{63}{(64-61)(65-62)}=\frac{63}{9}=7.
```

[Lean](Proof.lean) verifies this construction and coverage through 6 for every start. The [polynomial check](../Stabilization/scripts/README.md) proves that no expression makes 7 from 62 onward, even with fractions. The [first-occurrence check](../Stabilization/scripts/first/README.md) gives 30.

The constant answer covers the tail. Earlier terms depend on the rules. For instance, the OEIS table gives 7 at start 38 under exact integer division. Allowing fractions gives $40/(41-38(39/42))=7$, and the first missing integer becomes 28.

[Statement](Statement.lean) · [All six problems](../README.md) · [General theorem](../Stabilization/README.md)
