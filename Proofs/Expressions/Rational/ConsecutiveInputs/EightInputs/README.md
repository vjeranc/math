# Eight consecutive inputs · A143192

**Input** · 8,373 through 8,380

**Output** · 67, the smallest nonnegative integer you cannot make.

Use any subset of these eight numbers, each at most once, with $+,-,\times,/$ and parentheses. The following expression still gives 66 if you increase all eight inputs together.

```math
(8376-8373)((8378-8374)(8380-8375)+(8379-8377))
=3(4\cdot5+2)=66.
```

**Every start $x ≥ 8373$ gives 67.** Gilles A. Fleury reported in [A143192](https://oeis.org/A143192) that 67 first appears at start 1,042. The last time 67 can still be made is 8,372.

```math
\frac{8375}{(8377-8372)(8378-8373)(8379-8374)}
=\frac{8375}{5^3}=67.
```

The expression leaves 8,376 unused. This is allowed because the rule is *at most once*.

[Lean](Proof.lean) checks coverage through 66 at every start and the construction of 67 at 8,372. A [polynomial check](../Stabilization/scripts/README.md) excludes 67 at all later starts, including when fractions are allowed. The cutoff formula gives $1+67\cdot5^3-3=8373$. The [earlier starts](../Stabilization/scripts/first/README.md) are checked separately.

[Statement](Statement.lean) · [All six problems](../README.md) · [General theorem](../Stabilization/README.md)
