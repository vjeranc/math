# Seven consecutive inputs · A143191

**Input** · 1,854 through 1,860

**Output** · 29, the smallest nonnegative integer you cannot make.

Take any subset of the seven numbers. Use each at most once with $+,-,\times,/$ and parentheses. One expression gives 28 for this start and keeps working if all seven inputs increase together.

```math
((1857-1854)+(1859-1855))(1860-1856)=(3+4)\cdot4=28.
```

**Every start $x ≥ 1854$ gives 29.** This is the exact constant part of the sequence. The first 29 comes much earlier, at start 249, as Gilles A. Fleury reported in [A143191](https://oeis.org/A143191). At 1,853 the answer still has to be larger, since we can make 29.

```math
\frac{1856}{(1857-1853)(1858-1854)(1859-1855)}
=\frac{1856}{4^3}=29.
```

[Lean](Proof.lean) checks that 0 through 28 are always possible and 29 is possible at 1,853. A [polynomial check](../Stabilization/scripts/README.md) excludes 29 for every subsequent start even with fractions. A [separate check](../Stabilization/scripts/first/README.md) verifies that 249 is the first occurrence. The cutoff formula gives $1+29\cdot4^3-3=1854$.

[Statement](Statement.lean) · [All six problems](../README.md) · [General theorem](../Stabilization/README.md)
