# When the offsets cause extra cancellation

There are two different degrees. First treat every $Y_i$ as a separate variable. Then set $Y_i=X+i$. For example

```math
Y_0Y_4Y_5-Y_1Y_2Y_6=-12
```

after substitution. Both triples have sum 9 and sum of pairwise products 20. This cancels three leading coefficients at once.

For a polynomial expression with $n$ labels, ordinary degree $a$ and specialized degree $p$, the [degree argument](Quotients.md#one-final-division) gives $2a\le n+p$. The example above attains equality. That inequality would be useful for unrestricted fractions. Here is why the same induction cannot work on their raw numerators.

## Fourteen inputs in a window of sixteen

Use the following expression, keeping the raw numerator and denominator given by the usual fraction rules.

```math
F=\left(\frac{Y_5}{Y_1}-\frac{Y_6}{Y_2}\right)
  \left(\frac{Y_{12}}{Y_9}-\frac{Y_{13}}{Y_{10}}\right)
   Y_0Y_4Y_7Y_{11}-(Y_{15}-Y_3).
```

Write $A=Y_0Y_4Y_7Y_{11}$ and $B=Y_1Y_2Y_9Y_{10}$. The denominator is $B$ and the numerator is

```math
P=(Y_5Y_2-Y_6Y_1)(Y_{12}Y_{10}-Y_{13}Y_9)A-(Y_{15}-Y_3)B.
```

Before substitution the first term has degree eight and the second has degree five. After substitution the two parentheses in the first term equal 4 and 3. The last difference equals 12. The two products satisfy

```math
A=X^4+22X^3+149X^2+308X,\qquad B=A+180.
```

Thus $P=12(A-B)=-2160$. We have $2a=16>14=n+p$. All divisions are legal at nonnegative starts.

**The failure can grow linearly with width.** Multiply $F$ by $Y_{14}-Y_8$, using the two remaining labels. Take the product of $r$ copies shifted by $0,16,\dots,16(r-1)$. Now $n=16r$, $a=9r$, $p=0$. No constant slack in $2a\le n+p$ can fix this estimate.

This family cannot beat the cutoff. Already at $x=6$, $B=7\cdot8\cdot15\cdot16>6\cdot2160$ and $B$ increases. Every translated factor has magnitude less than one for $x ≥ 6$.

## Replacing the whole expression

The labels outside $B$ can be paired to give $(-9)\cdot10\cdot6\cdot4=-2160$. Consequently

```math
F=\frac{(Y_4-Y_{13})(Y_{15}-Y_5)(Y_{12}-Y_6)(Y_{11}-Y_7)}{Y_1Y_2Y_9Y_{10}}.
```

This reduces the ordinary numerator degree from eight to four and frees offsets 0 and 3. The denominator is unchanged. For the product above the reduced ordinary numerator degree is $5r$.

[Lean checks the replacement](Cancellation.lean) for every nonnegative start and every shift of the offsets. [The replacement rules](../../../../../Math/RationalExpressions/Consecutive/Replacement.lean) let us apply it inside any larger expression. They preserve legality by using a subset of the original labels without repetitions. They preserve the entire partial value, so a failed division in a larger expression also stays a failed division.

## What this suggests for the cutoff

A bound on the degrees of **some equivalent expression** can suffice where a bound on the degrees of **every syntax tree** fails. For example, for odd $k ≥ 11$ set $m=(k-1)/2$. If every potential hit of the first missing identity could be represented at that start by a tree with ordinary denominator degree at most $m$ and numerator degree at most $m+2$, the [central probe argument](Entropy.md#2-odd-widths) would exclude all late hits. The same implication holds for even $k ≥ 44$ by the rigidity argument there.

This example proves one such reduction. The [twelve-label obstruction](../DegreeObstruction/README.md) disproves the general polynomial degree bound for arbitrary fractions, even after rewriting. A reduction specifically for late hits remains open. [Recovery of smaller identities](../IdentityRecovery/README.md) is proved in Lean at every width $k ≥ 4$.
