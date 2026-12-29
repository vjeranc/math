# A sum of fractions with moving denominators

At a root of one denominator, all the other terms disappear after clearing fractions. The product of their denominators remains. An integer hit cannot use all of this product to absorb its size at many different roots. The reason is that the integers at those roots are consecutive translates of a single integer.

Use any subset of the inputs $Y_j=X+j$, $0\le j<k$, without repetitions. Combine fractions with binary additions and subtractions. On expanding the signs we obtain a sum

```math
F=\sum_i\frac{A_i}{B_i},\qquad B_i=\prod_{j\in J_i}Y_j,
```

where each numerator is a polynomial expression on at least one input, using $+,-,\times$. Absorb the signs into the $A_i$. All input sets are disjoint, including across terms. Empty denominator products allow polynomial summands. These trees permit arbitrarily many nonconstant divisions in separate summands.

**Theorem.** For $k ≥ 11$, write $m=\lfloor(k-1)/2\rfloor$, $d=k-m$, $D=d^m$. If the positive integer $t$ is missing as a constant identity in this class, then any nonnegative integer hit $F(x)=t$ satisfies

```math
x\le tD-m.
```

Consequently one may take the union of this class with either or both classes in [Quotients.md](Quotients.md). For the union's own first missing identity $t$, the **exact permanent cutoff** is $1+tD-m$. The union here allows a choice of rule for each entire expression. The usual witness $Y_m/\prod_{i<m}(Y_{i+d}-Y_i)$ is allowed by either rule in Quotients.md, and gives $t$ at $tD-m$. All the present denominators are nonzero for positive starts. The other rules already have the required exclusion of late hits and late zeros of divisors, with the estimates there still valid for any missing target in the union. For the class of sums alone this argument gives the upper bound. Its denominators need not accommodate that witness.

The proof here is outside Lean. The [twelve-input obstruction](../DegreeObstruction/README.md) belongs to this class. In that example we do not need to undo the seven cancelled degrees to bound a hit.

## A divisibility lemma for any integer polynomial

Suppose $H\in\mathbb Z[X]$ has an integer root $x>0$. At each selected label $j$ suppose $H(-j)\ne0$ and $V_j$ is a positive divisor of both $H(-j)$ and $M=(k-1)!$. Put $g_j=\gcd(x+j,V_j)$. Then

```math
x+j\le g_j\frac{|H(-j)|}{V_j},
\qquad
\prod_j g_j\le M^2. \qquad\text{(1)}
```

Indeed $(x+j)/g_j$ divides the nonzero integer $H(-j)/V_j$. For a prime $p$, at most $1+\lfloor(k-1)/p^a\rfloor$ of the $x+j$ are divisible by $p^a$. Sum this count over $1\le a\le v_p(M)$. The contributions of the ones and of the floors are each at most $v_p(M)$.

## Applying the lemma

Omit zero summands and prune identically zero subtrees in the numerators as in Quotients.md. Put $q_i=|J_i|$, $q=\sum q_i$, $Q=\prod_i B_i$, $P=\sum_i A_i Q/B_i$. Write $n_i$ for the number of labels of $A_i$, $a_i$ for its ordinary degree in separate variables and $p_i$ for its degree after substituting $Y_j=X+j$. Thus $\sum n_i+q\le k$ and $2a_i\le n_i+p_i$ by the polynomial lemma of Quotients.md. No specialization can make $H=P-tQ$ identically zero since $t$ is missing. Suppose $H(x)=0$ with $x>tD-m$, and let $h=\deg H\ge1$.

Partition each $J_i$ into the labels $C_i$ where $A_i(-j)=0$ and the remaining labels $R_i$. Divide $H$ by the product of $Y_j$ over all the $C_i$, obtaining an integer polynomial $H_\ast$ still vanishing at $x$. This is exact division since the factors are distinct. Write $r_i=|R_i|$, $R=\sum r_i$ and $s=\lvert\lbrace i:r_i>0\rbrace\rvert$. For $j\in R_i$,

```math
|H_*(-j)|=V_j\frac{|A_i(-j)|}{\prod_{\ell\in C_i}|\ell-j|},
\qquad V_j=\prod_{\ell\in \bigcup_{u\ne i}R_u}|\ell-j|.
```

The displayed quotient is a nonzero integer since the canceled factors divide $A_i$. The product $V_j$ divides $j!(k-1-j)!$, hence $M$. By (1),

```math
x+j\le g_j\frac{|A_i(-j)|}{\prod_{\ell\in C_i}|\ell-j|}. \qquad\text{(2)}
```

Order the distances to distinct labels from largest to smallest. The distance at position $v$ is at most $k-v$ because there are at least $v$ labels within distance $v-1$ of $j$, including $j$. For any polynomial expression at this probe, its absolute value is at most the product of the distances of its labels, each raised to at least 2 by replacing $w$ with $\max(2,w)$. This follows by induction since $a+b\le ab$ for $a,b\ge2$. Hence any such product on $v\le k-2$ labels is at most

```math
U_v=\frac{(k-1)!}{(k-1-v)!}.
```

### Two or more summands with remaining poles

Suppose $s ≥ 2$. The right side of (2) is at most $V_j|A_i(-j)|$, using $n_i+R-r_i$ distinct labels. Over the $s$ summands this count totals at most $k-q+(s-1)R\le k+(s-2)R$. If $s=2$ or $R\le k/2$, some count is at most $\lfloor k/2\rfloor$. Thus $x\le U_{\lfloor k/2\rfloor}$.

Otherwise $s ≥ 3$ and $R\ge u=\lfloor k/2\rfloor+1$. Every $n_i\le k-R-2$ because the other two summands each need a numerator label. Some remaining pole has $g_j\le M^{2/R}$ by (1). Thus

```math
x\le M^{2/R}U_{k-R-2}\le M^{2/u}\frac{M}{(u+1)!}.
```

Both estimates are too small by the numerical bounds below.

## No remaining pole or one summand with remaining poles

The remaining cases use the ordinary degrees. Let $a$ be the ordinary degree of $P$. Then

```math
2a\le k+\max(h,q).
```

Indeed let $v=\max_i(p_i-q_i)$. For $v ≤ 0$, the bound follows term by term from $2a_i\le n_i+p_i$. For a unique maximum $v>0$ we have $h=q+v$, giving the bound again. If a positive maximum is tied, for every $i$ there is some other summand using at least $v$ numerator labels, so $n_i+v\le k-q$. Thus $2(a_i+q-q_i)\le k+q-q_i$. In particular, whenever $h<q$ the cases $v ≤ 0$ and tied $v>0$ give

```math
2a_i\le k-q+q_i. \qquad\text{(3)}
```

If $s=0$, all denominators divide their numerators, so $q\le k/2$ and $h ≥ q$. If $s=1$ and $q\ge k-2$, (2) has $g_j=1$ and $n_i\le2$, so $x\le U_2$. Hence we may assume $q\le k-3$.

**When $h ≥ q$ or $q ≤ 2$, the usual central estimates suffice.** For $h ≥ 4$ in this case, $q\le\min(h,k-3)\le m+\lfloor(h-1)/2\rfloor$, and $a\le\lfloor(k+h)/2\rfloor\le m+\lfloor(h-1)/2\rfloor+2$. Apply Section 8 of [Entropy.md](Entropy.md). For $1\le h\le3$, we have $q\le3\le m-1$ and $a\le m+2$. Odd widths follow from Section 2 of Entropy.md. At even widths choose $c=m$. The estimate $|H(-c)|/(tD)\le e^{1/d}(e/d+1/e)<1$ and the four central probes in Quotients.md exclude a late root. These tests use $t\ge d^2/e$, which follows from the polynomial interval construction.

**When $s=1$, $h<q$ and $q ≥ 3$, just one summand has remaining poles.** Denote its index by $i$. At any $j\in R_i$ we have $g_j=1$. The single component entropy bound with scale $k$ gives

```math
|A_i(-j)|\le(k/e)^{a_i}\exp\left(\frac1k\sum_{\ell=0}^{k-1}|\ell-j|\right)
=(k/e)^{a_i}\exp\left(\frac{k-1}{2}-\frac{j(k-1-j)}k\right).
```

Using (3) and (2) always gives $x\le(5/16) k^{k/2}$, as follows.

* If $q_i<q$, the factor relative to $k^{k/2}$ is at most $1/\sqrt{k}\le5/16$.
* If an interior pole remains, take it. The factor is at most $e^{-1/2-(k-2)/k}<5/16$.
* Otherwise $q_i=q\ge3$ and the remaining poles are endpoints. If just one remains, there are at least two canceled labels, one at distance at least two. If both endpoints remain, some canceled label is at distance at least two from one endpoint. Choose that endpoint in (2). The factor is at most $e^{-1/2}/2<5/16$.

## Numerical bounds

The polynomial identities in [Coverage.lean](../Coverage.lean) and the positional construction give

```math
t\ge T=\max\big(134,\max_{b\ge2,\ n\ge1,\ 4n+b\le k+3} b^n\big).
```

For $k ≥ 11$ all three quantities

```math
U_{\lfloor k/2\rfloor},\qquad
M^{2/u}\frac{M}{(u+1)!},\qquad
\frac{5}{16}k^{k/2}
```

are strictly less than $TD-m$. The accompanying [integer check](scripts/split_bounds.py) verifies this for $11\le k<128$, without enumerating trees. For $k ≥ 128$, each quantity is at most $k^{k/2+2}$ since $M^{2/u}\le k^4$ and $k-u-2\le k/2-2$. Taking $n=\lfloor k/6\rfloor\ge k/7$, $b=k+3-4n\ge32$ gives $T\ge2^{5k/7}$. Also $D\ge(k/2)^{k/2-1}$. Now $3\log_2 k/k\le21/128<5/7-1/2$, so $TD>2k^{k/2+2}$. This proves all required strict bounds.
