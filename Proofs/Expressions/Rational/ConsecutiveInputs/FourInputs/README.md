# Four consecutive inputs · A143190

**Input** · 15, 16, 17, 18

**Output** · 5, the smallest nonnegative integer you cannot make.

Choose any subset and use each chosen number once, in any order, with $+,-,\times,/$ and parentheses. Fractions are allowed. The differences $16-15$, $17-15$ and $18-15$ give 1, 2 and 3. Also $(16-15)-(18-17)=0$ and $(17-15)(18-16)=4$. All these expressions keep their values if you shift every input by the same amount.

**The first gap is 5 for every start $x ≥ 15$.** Here the first occurrence and the permanent cutoff coincide. Starting just one earlier still gives $15/(17-14)=5$. The actual gap at start 14 is 10.

[Lean](Proof.lean) checks coverage through 4 at every start and the construction of 5 at 14. The [polynomial check](../Stabilization/scripts/README.md) excludes 5 from 15 onward. The [finite check](../Stabilization/scripts/first/README.md) covers the earlier starts. The constant answer applies to the whole tail. Earlier answers require a separate calculation.

Gilles A. Fleury's [A143190](https://oeis.org/A143190) dates to 2008. Its [table](https://oeis.org/A143190/b143190.txt) labels the inputs 0 through 3 as row 1. Thus the start 15 above corresponds to row 16.

[Statement](Statement.lean) · [All six problems](../README.md) · [General theorem](../Stabilization/README.md)
