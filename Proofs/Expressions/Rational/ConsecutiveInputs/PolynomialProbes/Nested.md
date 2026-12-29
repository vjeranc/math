# A sum of nested fractions anywhere in the tree

**Example.** At width 30, take the following five fractions, one for each $i=0,\ldots,4$, writing $Y_j=X+j$.

```math
 F_i=\frac{Y_{5i}}{Y_{5i+4}+Y_{5i+1}/(Y_{5i+2}Y_{5i+3})}.
```

Join them using any additions and subtractions. Use the resulting subtree once, anywhere in a larger expression on the remaining five inputs, with any of the four operations. For the first missing identity $t$, every legal hit satisfies

```math
 x < 2.5\cdot 10^{16}t,\qquad
 tD-m=72\,057\,594\,037\,927\,936t-14.
```

This rules out a late hit simultaneously for every outer tree. The result uses the [Lean divisibility theorem](README.md). The application and bounds below are outside Lean.

## Statement

Let $k ≥ 25$ and choose $r$ with $5r\le k\le6r$. Take the same construction with $0\le i<r$. Let $s=k-5r$, $m=\lfloor(k-1)/2\rfloor$ and $D=(k-m)^m$. If the whole tree is not identically $t$ and $t ≥ 2$ is an integer, every defined hit at a nonnegative integer $x$ satisfies

```math
x<tD/2\le tD-m .
```

In particular this holds for a missing identity. There is no assumption on the depth or arrangement of the outer operations. Any subset of the remaining inputs may be used, each at most once.

## What survives the outer operations?

Put $z_i=X+5i+3$. The uncanceled raw numerator and denominator of $F_i$ are

```math
 N_i=(z_i-3)(z_i-1)z_i,\qquad q_i=z_i^3-2.
```

Thus the sum has denominator $Q=\prod_i q_i$ and numerator $P=\sum_i\pm N_i\prod_{j\ne i}q_j$. The cubics are distinct irreducibles since $z^3-2$ has no rational root. None vanishes at $x ≥ 0$.

Each of the four raw combination rules is linear in either child's pair when the other is held fixed. So the target equation is

```math
 H=UP+VQ,\qquad H(x)=0,\qquad H\ne0,
```

where $U,V$ have integer coefficients and degree at most $s$. At any root $\gamma$ of any $q_i$ we have

```math
 |U(\gamma)|,|V(\gamma)|\le 2t(k+2)^s.
```

The same bound holds for the sum of absolute coefficients of each polynomial. Indeed substitute the formal pair $(1,0)$ or $(0,1)$ for $(P,Q)$ to extract $U$ or $V$. The norm $\max(\lVert A\rVert,2\lVert B\rVert)$ on a raw pair is submultiplicative under the four rules, both for absolute values and for sums of absolute coefficients. The formal pair costs at most 2. Each remaining input costs at most $k+2$ since $|\gamma+5i+3|=\sqrt[3]2$. The final subtraction of $t$ times the denominator costs at most $t$ since $1+t/2\le t$.

If $U=0$, then $V(x)=0$ and $V$ is nonzero. Its integer leading coefficient gives $x\le2t(k+2)^s$ by comparison to all lower terms for $x ≥ 1$. This already fits the bound below.

## Simultaneous tests at the cubic roots

For $U ≠ 0$ take the indices with $q_i\nmid U$. Their number $R$ satisfies

```math
 R\ge R_0=r-\lfloor s/3\rfloor\ge 2r/3.
```

For each of them,

```math
 H\equiv\left(\prod_{j\ne i}q_j\right)(\pm N_i U)\pmod{q_i}.
```

Write $R(G,F)$ for the absolute resultant. Evaluation at $z=3,1,0$ gives $R(q_i,N_i)=25\cdot1\cdot2=50$. For $a=5(j-i)$,

```math
 R(q_i,q_j)=|a|^3(a^6+108).
```

Indeed in the product over all ordered differences of roots of $z^3-2$ the three diagonal terms give $a^3$. The six off-diagonal differences are the six roots of $w^6+108$, as follows by writing the roots as $\sqrt[3]2$ times the cube roots of unity.

Let $M$ be the least common multiple of the $r$ row products $\prod_{j\ne i}R(q_i,q_j)$, including inactive indices. Both the common factor and the overlap rows in the [product theorem](README.md) divide $M$. The remaining resultants are nonzero and bounded by $50(2t(k+2)^s)^3$. Since $q_i(x)>x^3$,

```math
 x^{3R}<M^2\big[50(2t(k+2)^s)^3\big]^R,
 \qquad
 \frac{x}{t}< 2\sqrt[3]{50}(k+2)^s M^{2/(3R_0)}.
```

This last upper bound works also for $U=0$.

## A bound for all widths by induction

Set $G_j=(5j)^6+108$ and

```math
 M_r=\left(\prod_{j=1}^{r-1}(5j)^3G_j\right)
     \left(\prod_{j=1}^{\lfloor(r-1)/2\rfloor}G_j\right).
```

Every row divides $M_r$. In row $i$ the cubed distances contribute exactly $5^{3(r-1)}(i!(r-1-i)!)^3$, which divides $5^{3(r-1)}((r-1)!)^3$. Each $G_j$ can occur twice only if $j\le\min(i,r-1-i)$. This proves $M\mid M_r$.

For $5r\le k\le6r$ we have

```math
 \frac{D}{16(k+2)^s}\ \ge
 \frac{(k/2+1)^{5r-k/2-1}}{16\cdot 2^{k-5r}}
 \ \ge\ L_r:=\frac{(3r+1)^{2r-1}}{2^{r+4}}.
```

Indeed $D\ge(k/2+1)^{k/2-1}$, with equality at even widths. At odd widths use $(1+1/(k+1))^{k/2-1}<\sqrt{e}<\sqrt{(k+1)/2}$. The middle expression decreases with $k$ since its logarithmic derivative is at most $1-\tfrac12\log(k/2+1)-\log 2<0$.

It suffices to prove $M_r^{2/(3R_0)}<L_r$, since $2\sqrt[3]{50}<8$. We have $r ≥ 5$. For $r=5,6$ one has $R_0\ge4$. Direct multiplication gives

```math
 M_5<6.1\cdot10^{47}<(10^8)^6<L_5^6,\qquad
 M_6<2.4\cdot10^{60}<(10^{11})^6<L_6^6.
```

The width 30 example follows from $8\cdot32^5(6.1\cdot10^{47})^{1/6}<2.5\cdot10^{16}$.

For $r ≥ 6$ we prove $M_r<L_r^r$ by induction from the second base case. We have

```math
 \frac{M_{r+1}}{M_r}\le4(5r)^{15},\qquad
 \frac{L_{r+1}}{L_r}>\frac{(3r+4)^2}{2}>4r^2.
```

Only one new distance and at most one extra $G_j$ enter the first ratio. The second ratio implies $L_r>10^7r$ from $r=6$ onward. Therefore

```math
 \frac{4(5r)^{15}}{(4r^2)^{r+1}}
 \le\frac{5^{15}}{4^6}r<10^7r<L_r .
```

This proves $M_{r+1}<L_r^{r+1}(4r^2)^{r+1}<L_{r+1}^{r+1}$. Since $R_0\ge2r/3$, the induction proves the required bound.

## Division guards and the cutoff

The same bound works for a nonzero raw numerator of any subtree containing the sum. In that case extract $U,V$ from the numerator alone, hence the factor $t$ in their bounds may be replaced by 2. Such a guard has no zero at $x ≥ D$. Guards in the five-input fractions are positive for $x ≥ 1$. Guards on branches disjoint from the sum involve at most $s$ inputs, so their nonzero raw numerators have coefficient sum at most $(k+2)^s<D$ and no root at $x ≥ D$.

Consequently, for every $k ≥ 25$ one may extend the [one-final-division rule](../MatchedInputs/Quotients.md) by also allowing the trees in this note. With $t$ the first missing identity for the enlarged rule, its exact cutoff is $1+tD-m$. The polynomial witnesses and the last hit at $tD-m$ belong to the original rule. Its upper bound uses only that $t$ is missing there and the numerical lower bounds provided by its polynomial identities. The present proof excludes late hits in the added trees. Every smaller identity stays legal by the guard bounds for its class.
