# A sharp bound using the ordinary degrees of the raw numerator and denominator

Use any nonempty subset of $Y_i=X+i$, $0\le i<k$, once each, with rational arithmetic and no scalar leaves. Let $t$ be the first missing positive constant identity, $m=\lfloor(k-1)/2\rfloor$, $d=k-m$, $D=d^m$. Keep raw polynomial pairs $(P,Q)$ over the separate leaf symbols with the ordinary fraction rules and no cancellations. Write $\nu_P,\nu_Q$ for their **ordinary total degrees in the separate symbols**, before substituting consecutive inputs.

**Theorem.** Suppose $\nu_Q\le m$ and $\nu_P\le m+2$. For odd $k ≥ 11$ and even $k ≥ 44$, every nonnegative integer hit at $t$ satisfies

```math
x\le tD-m.
```

There is no assumption on how far the degrees fall after specialization. In particular the tree need not be generically affine, homogeneous, or formed from differences. The parallel-difference witness attains the bound. This proves sharpness within the class. It does not exclude trees of arbitrary ordinary degrees or certify the absence of holes in smaller identities.

More generally, replace $\nu_P\le m+2$ by $\nu_P\le m+s$, $s ≥ 0$. For odd widths it suffices to have $t\ge e(d/e)^s$. For even widths it suffices to have $t\ge d^4(d/e)^s$, still with $d ≥ 23$.

For the first version, $t>\lfloor k^2/4\rfloor$ by the [interval construction](../../../../../Math/RationalExpressions/Consecutive/Interval.lean). This gives $t\ge d^2/e$ for $k ≥ 11$. For even widths with $d ≥ 23$ the [positional construction](../../../../../Math/RationalExpressions/Consecutive/Positional.lean) gives $t\ge d^6$ since $4\cdot6+d\le k+3$. These inequalities also hold for any missing positive identity. The argument here is outside Lean.

## 1. The entropy bound

Let $w_i$ be the absolute numerical values of the leaves at an evaluation point. Substitute $e w_i/d$ into the raw fraction rules, replacing all subtractions by additions. Multiply both resulting components by $\exp(-\sum_i w_i/d)$ to obtain $(a,b)$. At a node the normalization factors multiply, so one combines the normalized child pairs by the same nonnegative rules. The two components bound the correspondingly weighted absolute polynomial sums. Disjoint supports imply that in each component the monomials have coefficients $\pm1$ and the two supports are disjoint. This follows by restriction to the two child variable sets, so replacing minus signs by plus signs does not increase the ordinary degrees.

The following region is closed under the rules.

```math
0\le a,b\le1,\qquad
a\le g(b),\qquad
g(b)=
\begin{cases}
1& b\le e^{-1},
\\ -e b\log b& b\ge e^{-1}.
\end{cases}
```

For a leaf the pair is $(e u e^{-u},e^{-u})$ with $u=w_i/d$. In general put $v_i=\min(1,-\log b_i)$ with $v_i=1$ if $b_i=0$. Thus $a_i\le e v_i e^{-v_i}$ and $b_i\le e^{-v_i}$. For a sum the output numerator is at most $e(v_1+v_2)e^{-v_1-v_2}\le1$. If $b_1 b_2>e^{-1}$ the exponents are untruncated and this is exactly $g(b_1b_2)$. Products and quotients decrease both coordinates relative to the first child, so preserve the region since $g$ decreases.

In particular $b+a/e\le1$. At an evaluation with $S=\sum w_i$, scaling back each monomial gives

```math
|Q|\le b(d/e)^m e^{S/d},\qquad
|P|\le a(d/e)^{m+s}e^{S/d}.
```

For $t\ge e(d/e)^s$, therefore,

```math
|P-tQ|\le t D\exp\bigl((S-md)/d\bigr). \qquad\text{(1)}
```

When bounding a single component we may assign zero weight to every label absent from that component. We may include unused labels in upper bounds since weights are nonnegative.

Write $H(X)=P(X)-tQ(X)$ after substituting $Y_i=X+i$. If there is a legal hit, $H$ cannot vanish identically by the definition of $t$. At an integer hit $x$ put $A(X)=H(X)/(X-x)\in\mathbb Z[X]$. Its degree is at most $k-1$.

## 2. Odd widths

Suppose $x>tD-m$. For $k=2m+1$, at $X=-m+z$ with integral $|z|\le m$ the full sum of weights is $md+z^2$. Inequality (1) gives $|A(-m)|<1$, hence zero. Test the next four values $z=2,-1,1,-2$ in that order. Each earlier zero forces the corresponding monic linear factor of $A$, so the absolute value at each next point, if nonzero, is at least $2,3,2,24$ respectively. But it is bounded by

```math
\frac{tD}{tD-2}\exp(4/d)<2
```

since $d ≥ 6$ and $tD\ge6^5$. Thus all five central probes are zero. At each successive distance $r ≥ 3$ from the center, the previous $2r-1$ consecutive zeros force a divisor $(2r-1)!$, whereas the absolute value is at most $2 e^r<(2r-1)!$. This uses $r^2/d\le r$ and $tD>2m$. All $k$ probes vanish, impossible for $A$.

## 3. Even widths and the central probes

Now $k=2m+2=2d-2$, $d ≥ 23$, $t\ge d^4(d/e)^s$. Set $\eta=4d^{-4}$. Again suppose $x>tD-m$. Every raw denominator misses at least one of its own labels. This holds for a leaf and persists since a denominator contains the first child's denominator as a factor and the other factor comes from a disjoint child.

Choose such a missing label $j$ and let $c$ be the farther of $m,m+1$ from $j$. Write $Z=X+c$ and $R=x+c>tD$. For $Z=z$ integral in the window of probes $X=-i$, the full weight sum is at most $md+1+|z|+z^2$, with equality at zero. At the five central probes $z=-2,\ldots,2$, (1) gives $|A(-c+z)|<2$. The values must all be the same. In fact integer polynomial values at points at distance at least three are congruent modulo that distance, so the four noncentral values agree. Their common value subtracted from the polynomial gives a multiple of $(Z-2)(Z-1)(Z+1)(Z+2)$, forcing agreement at zero too.

This common value is $+1$ or $-1$. Otherwise the same factorial argument as before extends the zeros to every probe: at distance $r ≥ 3$ the bound is at most $2 e^r$ since $1+r+r^2\le dr$ for $3\le r\le d-2$. If $r=d-1$, use the sharper value of the weight sum on the longer side, $md+1-r+r^2$, which also suffices.

When the common value is $1$ or $-1$, $H$ agrees with a signed linear polynomial at these five probes. In what follows write $P(z),Q(z)$ in the centered coordinate $Z$. Since $|P(z)|/(tD)\le e^{7/d}d^{-4}$ at the five probes and $2e^{7/d}+d^4/(tD)<4$, we get

```math
|Q(0)|>(1-\eta)D,\qquad
|Q(\pm1)-Q(0)|<\eta D. \qquad\text{(2)}
```

Omitting $j$ in the bound for $Q$ gives $|Q(0)|\le D\exp((1-|j-c|)/d)$. Thus $|j-c|=1$ and no further nonzero-weight label can be absent, since $e^{-1/d}<1-\eta$. In particular $j$ and $c$ are the two central labels. We now have $|Q(0)|\le D$ and $|H(0)|=R>tD$, so $P(0)\ne0$.

## 4. Rigidity near the entropy bound

Consider a tree on **positive integer weights** with normalized numerator $a>1-\eta$. Then its numerator is a product of signed sums of leaves, each sum having total absolute weight exactly $d$. Its raw denominator is one, up to sign.

Indeed every normalized denominator satisfies $b\le e^{-1/d}$ since it omits a positive-weight label. A division at the root is therefore impossible. At a multiplication both factors have numerator above $1-\eta$, so proceed by induction. A singleton has weight $d$ by the maximum of $e u e^{-u}$ and the spacing $1/d$. For this and subsequent uses, if $u ≥ 0$ and $|u-1|\ge1/d$, then $1-e u e^{-u}\ge1/(2e d^2)>\eta$ by integrating the derivative.

At an addition flatten all additions and subtractions at the top into a signed sum of at least two summands. Let $v_i=\min(1,-\log b_i)$ for the normalized pairs of these summands. Each $v_i\ge1/d$. The sum has normalized numerator at most $e v e^{-v}$ with $v=\sum v_i$, so $|v-1|<1/d$. No $v_i$ is truncated, as any other summand contributes at least $1/d$.

A summand that is a product has numerator at most $(e/4)g(b_i)$. Indeed the two child exponents sum to $v_i\le1$, and their product is at most $v_i^2/4$. For a quotient the numerator is at most $e^{-1/d}g(b_i)$, since the right denominator is at most $e^{-1/d}$ and the left numerator is at most $g(b_i)$ by monotonicity. Either defect would reduce the normalized sum from its bound by at least

```math
(1-e^{-1/d})e v_i e^{-v} \ge 1/(4d^2)>\eta.
```

Thus the summands are all leaves and their total weight must equal $d$. This proves rigidity.

## 5. Removing the central zero

Set the central variable $Y_c$ to zero symbolically, **leaving all other labels independent**. Follow the zero through the raw pair before evaluating the other variables at $Z=0$. This is purely polynomial evaluation and does not assume legality at zero. If the central label was unused there is no branch to remove.

While one coordinate is zero, a product or quotient keeps one coordinate zero and multiplies the other by a scalar sibling component. Addition with a zero denominator also keeps that denominator zero, multiplying the numerator by the sibling denominator. Eventually an addition with zero numerator must occur, since both final components are nonzero. There the pair becomes the sibling pair multiplied by the surviving factor from the zero branch, up to signs. All higher raw operations are separately homogeneous in a child pair, so this factor persists in both final components.

Thus the final $Q(0)$ is a product of disjoint scalar components from the zero path and the pruned tree's denominator. By (2) its normalized majorant exceeds $1-\eta$, using only labels other than $j$ and the weight sum $md$. The pruned tree has a missing denominator label among its surviving leaves. That label is absent from the whole product by disjointness. The original missing label $j$ remains absent after setting $Y_c=0$ symbolically. Thus the pruned tree's missing label must be $j$ because any further missing label has positive weight and its loss is impossible by (2). In particular $j$ did not occur on the removed branch. Each scalar factor in the surviving product must be a numerator, since a denominator would omit another nonzero label. Each of these numerators has normalized value above $1-\eta$, hence is a product of signed sums by Section 4. No addition with a zero denominator can have occurred. The removed branch, in its original variable $Z$, was therefore $\pm Z/G$, where $G$ is a product of those signed sums, possibly empty. This follows directly by following the sole factor $Z$ through the products and quotients: the scalar numerator factors are all on the opposite coordinate, with complementary denominators one.

The pruned tree's denominator misses only $j$. On the path from $j$ to the root there can only be divisions with this branch in the numerator. A sum, product or division in the opposite direction would omit another label from the sibling denominator. The pruned tree therefore has the form $\pm Y_j/K$ where $K$ is a product of sibling numerators. They again satisfy Section 4. Multiplying $G$ and $K$ gives exactly $m$ groups of weight $d$, using all positive weights except $j$. Each group has absolute value $d$ at zero, since a signed cancellation would cost a factor at least $2/d$ below the maximum. Orient their signs so each group reads $d+u_i Z$. Here $u_i$ is an integer of absolute value at most $2\sqrt d$, since each positive weight occurs at most twice and a group of $a$ labels has weight at least $a^2/4$.

If the zero label was unused the same argument applies with $G=1$ and no insertion. Otherwise restore $\pm Z/G$ at its original addition. Up to signs the two possibilities are

```math
\begin{array}{ll}
P=Y_jG\pm Z L,\quad Q=GK &\text{(insertion on the numerator path)},
\\ P=Y_jG,\quad Q=GK\pm Z L &\text{(insertion within a denominator sibling)}.
\end{array}
```

Here $L$ is a subproduct of $K$. In the second case it is a strict subproduct because inserting into a signed sum deletes that group from the perturbation, and inserting into a product deletes all groups of the replaced subtree.

## 6. The two neighboring probes force balanced sums

If the perturbation in $Q$ omits exactly one factor of $GK$, absorb it into that factor by changing its slope by one. The new slope bound is $2\sqrt d+1<d/2$. Otherwise, with $\mathcal J$ the set of omitted factors, the perturbed $Q$ is, up to sign,

```math
Q(Z)=\prod_i(d+u_i Z)\left(1+\frac{\sigma Z}{\prod_{i\in\mathcal J}(d+u_i Z)}\right),\qquad
\sigma=\pm1,\quad |\mathcal J|\ge2.
```

Without perturbation just omit the parenthesis. Put $V=\sum u_i^2/d^2$. The product of the unperturbed factors at $Z=\pm1$, divided by $D^2$, is at most $1/(1+V)$. If $V>0$, then $V\ge1/d^2$. The product of the two parentheses is at most $1+16V/d$. Indeed the cross term is negative. For $|\mathcal J|\ge3$ the two linear corrections have absolute sum at most $2(2/d)^3$. For two omitted slopes $u,v$ their signed sum has magnitude

```math
\frac{2d|u+v|}{(d^2-u^2)(d^2-v^2)}
\le\frac{4(u^2+v^2)}{d^3},
```

using integrality and $|u|,|v|\le d/2$. Consequently $|Q(1)Q(-1)|/D^2$ would be at most

```math
\frac{1+16V/d}{1+V}\le1-\frac{1-16/d}{d^2+1}<(1-\eta)^2,
```

contradicting (2) and $|Q(0)|=D$. Thus every slope vanishes. The absorbed-perturbation case is impossible because it would partition $2m+1$ labels, counting the zero label, into balanced signed sums of even cardinality.

## 7. The remaining linear equations

Now all $m$ groups are constant with absolute value $d$. Write $g$ and $\ell$ for the number of groups in $G$ and $L$. Without the zero label the equation reduces to $x+j=tD$, which gives the claimed bound. With it, $H$ is affine with slope of absolute value one by the central probe result.

* Insertion on the numerator path would require $|\pm d^g\pm d^\ell|=1$, impossible for $d ≥ 3$.
* Insertion in a denominator sibling requires $|\pm d^g\pm t d^\ell|=1$. If $g=0$ this contradicts $t>2$. Otherwise $\ell=0$ and $t=d^g\pm1$ with $1\le g\le m-1$. Both possibilities are representable by constant identities. Use $g$ parallel pairs of length $d$ starting at offsets $0,\ldots,g-1$ and one unit difference between the two middle labels. This contradicts the choice of $t$.

This completes the proof.

## 8. A stronger ordinary-degree test when the specialized degree is at least four

Let $k ≥ 11$. This section allows **positive real** roots of the specialized $H=P-tQ$ and only needs $t\ge d^2/e$. Write $h=\deg H\ge4$. For a root $x>tD-m$ one necessarily has

```math
\boxed{\quad \nu_Q\ge m+\lceil h/2\rceil
\quad\text{or}\quad
\nu_P\ge m+\lceil h/2\rceil+2.\quad}
```

To see this, put $r=h-1$ and $\rho=\lfloor r/2\rfloor$. If neither inequality holds, the bounds on the two ordinary degrees are $m+\rho$ and $m+\rho+2$ respectively. Put $c=(k-1)/2$. At the point $X=Z-c$ with real $Z$, one has

```math
S=\sum_{i=0}^{k-1}|Z+i-c|\le md+1+Z^2.
```

For even width the left side equals $(m+1)^2+j^2+2j(Z-j)$ on the positive half of the interval $j-1/2\le Z\le j+1/2$ for $0\le j\le m+1$. Beyond these intervals the same final linear expression applies. For odd width the values at nonnegative integer $Z=j$ through $m$ are $md+j^2$. Linear interpolation between them adds at most $1/4$ to the quadratic, and the final linear piece is bounded in the same way. Negative $Z$ follows by symmetry.

The entropy bound therefore gives

```math
|H(Z-c)|\le t D (d/e)^\rho \exp((1+Z^2)/d).
```

Interpolate the polynomial $A(X)=H(X)/(X-x)$ on the $r+1$ probes $Z_i=(i-r/2)\sqrt{2d/r}$. Each has $|Z_i|\le d$, since $r\le k-1$. The absolute leading coefficient of $A$ is at least one, since it is the leading coefficient of $H$. Bounding it by Lagrange interpolation gives

```math
1\le \frac{tD e^{1/d}}{tD-d}
       (d/e)^{\rho-r/2} F_r,
\qquad
F_r=\frac{(r/2)^{r/2}}{r!}
\sum_{i=0}^r\binom ri \exp\left(-\frac{2i(r-i)}r\right).
```

The first factor is less than $5/4$ because $d ≥ 6$ and $m ≥ 5$. The product of the other factors is less than $4/5$. For $r ≥ 11$, use $F_r\le(2r)^{r/2}/r!$, less than $0.61$ at $r=11$ and decreasing since the ratio of successive bounds is at most $\sqrt{2e/(r+1)}$.

For $3\le r\le10$ the following rational checks suffice. Set $u_i=2i(r-i)/r$ and replace $\exp(-u_i)$ by $(\sum_{j=0}^5u_i^j/j!)^{-1}$. Bound $(d/e)^{\rho-r/2}$ by 1 except at $r=3$, where it is at most $\sqrt{11/24}$. Squaring and comparing rational numbers gives the upper bounds below.

| $r$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper bound | .744 | .770 | .487 | .285 | .156 | .081 | .041 | .020 |

This contradicts the interpolation inequality and proves the test.

## 9. How much cancellation could still matter?

For example, at width **100**, the first missing identity does not need to be known to obtain the following necessary conditions.

* For a hit beyond the proposed last start, the specialized equation $H=P-tQ$ must have degree $h ≤ 40$. Either $\nu_P-h\ge45$ or $\nu_Q-h\ge29$.
* For a smaller identity to fail there through division by zero, some divisor's raw numerator must have specialized degree $h ≤ 18$ and must have lost **at least 61 degrees**.

The first test compares degrees to the target equation. This includes cancellation between $P$ and $tQ$ as well as within a component. The second test measures the degree loss in a single component.

### Finite test

Let $k ≥ 44$. Choose any lower bound $T ≤ t$ with $T\ge d^6$. One such choice is the largest $b^n$ with $b ≥ 2$, $n ≥ 1$ and $4n+b\le k+3$ by the [positional theorem](../../../../../Math/RationalExpressions/Consecutive/Positional.lean). Define

```math
s=\left\lfloor\log_{d/e}(T/d^4)\right\rfloor,\quad
g=\left\lfloor\log_{d/e}(T/e)\right\rfloor,\quad
L(h)=\begin{cases}0&1\le h\le3,\\ \lfloor(h-1)/2\rfloor&h\ge4.\end{cases}
```

For a late integer hit we must have

```math
\nu_P>m+s+L(h)\quad\text{or}\quad\nu_Q>m+L(h).
```

For $h ≤ 3$ this is Sections 1–7. For $h ≥ 4$ use Section 8 with $s$ extra degrees for the numerator instead of two. Inequality (1) still holds with the extra common factor $(d/e)^{L(h)}$ since $t\ge e(d/e)^s$.

For a late zero of an individual guard $G$, the raw numerator of a divisor in an identity, we must have

```math
\nu_G>m+g+L(h),\qquad h=\deg G(X).
```

Indeed, the single component estimate for $G$ otherwise gives the bound in (1) with an extra factor $(d/e)^{L(h)}/e$. For $h ≥ 4$ use the same interpolation. For lower degrees the absolute value at a central probe is at most $tD e^{1/d-1}<tD$. The integer zeros propagate by Section 2 for odd widths and by the [four central probes](Quotients.md#common-estimates) for even widths. A guard of a valid identity cannot vanish identically.

We can simultaneously impose the [degree-sensitive root estimate](../Stabilization/RootBounds.md#a-degree-sensitive-bound-for-positive-real-roots)

```math
B_k(h)=(k-h)!\sqrt{\frac{k\binom{2k-h}{h-1}}{\binom{2k-2h}{k-h}}}.
```

For a hit we need $(9/4)T B_k(h)>TD-m$, since the original bound with $t$ gives $(9/4)B_k(h)>D-m/t\ge D-m/T$. For a guard we need $(9/4) B_k(h)>TD-m$. In the proof of that estimate a single component has norm bounded without any target multiplier, so the factor $t$ drops out entirely.

The [exact arithmetic check](scripts/exceptional.py) squares these inequalities and uses rational bounds on $e$. At $k=100$ it uses $T=23^{20}$, $s=16$, $g=21$. It tests only degrees $1,\ldots,k$.

### As the width grows

Choose $b$ near $k/\log k$ and $n=\lfloor(k+3-b)/4\rfloor$. With $T=b^n$ we have $\log T=(1/4+o(1))k\log k$ and $s,g=(1/4+o(1))k$. Uniformly for $1\le h\le k$, the factorial estimate and the exponential bound on binomial coefficients give

```math
\log B_k(h)=(k-h)\log k+O(k).
```

As $\log D=(1/2+o(1))k\log k$, the two degree tests give $h\le(1/2+o(1))k$ for a hit and $h\le(1/4+o(1))k$ for a guard. Substituting these into the ordinary-degree conditions gives

```math
\begin{aligned}
\text{hit:}\quad &\nu_P-h\ge(1/2-o(1))k
       \quad\text{or}\quad \nu_Q-h\ge(1/4-o(1))k,
\\ \text{guard:}\quad &\nu_G-h\ge(5/8-o(1))k.
\end{aligned}
```

These are necessary conditions. The guard bound concerns a particular expression. The [recovery theorem](../IdentityRecovery/README.md) ensures that even if one expression fails, the target remains available on a subset of its labels. To replace the unrestricted exclusions it suffices to rule out surviving late hits of the first missing identity.
