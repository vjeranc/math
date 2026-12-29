# Six consecutive inputs · A060316

**Input** · 207, 208, 209, 210, 211, 212

**Output** · 13, the smallest nonnegative integer you cannot make.

Use each input at most once with $+,-,\times,/$ and parentheses. For example, $(210-207)(212-208)=12$. Both differences keep their values when all six inputs increase together.

**The first gap is 13 for every start $x ≥ 207$.** It first equals 13 at 83. The answer can change again before 207. At 206 we can still make 13.

```math
\frac{208}{(210-206)(211-207)}=\frac{208}{16}=13.
```

The first missing integer at that start is 19. This shows why 83 and 207 answer different questions.

[Lean](Proof.lean) proves coverage from 0 through 12 at every start and verifies the construction at 206. The [polynomial check](../Stabilization/scripts/README.md) excludes 13 from 207 onward, even with fractions. This gives the exact constant tail. The [finite calculation](../Stabilization/scripts/first/README.md) determines the first occurrence separately.

Jean-Marc Rebert introduced [A060316](https://oeis.org/A060316) in 2001. Gilles A. Fleury recorded the limit 13 and first occurrence 83 in 2008. The sharp permanent cutoff is the additional result here.

[Statement](Statement.lean) · [All six problems](../README.md) · [General theorem](../Stabilization/README.md)
