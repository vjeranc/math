# A large constant numerator inside an arbitrary tree

Write $k$ for the width, $m=\lfloor(k-1)/2\rfloor$, $d=k-m$, $D=d^m$ and $t$ for the first missing positive identity. A hit is **late** when $x>tD-m$. We may take a hit on an inclusion-minimal set of labels. Every edge value is then nonzero at the hit. Indeed a zero contributing to a nonzero answer must eventually meet a nonzero sibling at an addition or subtraction. Discard the zero subtree and absorb any minus sign by using magnitudes, or orient the operations on the path from the positive target to that nonzero sibling. Equivalently, the arguments below apply directly to any exposed subtree for which the rest of the tree is a nonsingular fractional linear function of that subtree at the hit.

## A necessary degree inequality

Suppose a subtree on $n$ labels has raw numerator $C$ specializing to a nonzero constant and denominator $Q$ of specialized degree $q$. Suppose the ordinary degree of that denominator is also $q$. There is no restriction on the other $u\le k-n$ labels, which may be arranged with arbitrary nested fractions.

For all sufficiently large $k$, any late hit in which this subtree is active requires

```math
q\le u+1.
```

To see this, orient the equation at the edge leaving this subtree. At the hit, $C/Q(x)=A(x)/B(x)$, where $A,B$ are the integer raw components of a tree using only $t$ and the $u$ outside labels, up to signs. The active path guarantees that $A(x)$ and $B(x)$ are nonzero. The fraction bound gives $|B(x)|\le t(x+k)^u\le2t x^u$ for large $k$. We have $|C|\le k^k$ by evaluating the raw numerator at zero with the same bound.

As the ordinary and specialized denominator degrees agree, the leading term of $Q(x)$ has magnitude at least $x^q$ and the remaining terms together have magnitude at most

```math
2^n x^q\left((1+k/x)^q-1+1/x\right).
```

Indeed there are at most $2^n$ squarefree monomials of coefficient $\pm1$. A monomial of degree $q$ contributes at most $(x+k)^q-x^q$ below its leading term, and a lower-degree one contributes at most $(x+k)^{q-1}$. The displayed bound dominates both. It is $o(x^q)$ since $x>tD-m$. Consequently

```math
x^{q-u}\le4t |C|\le4t k^k.
```

But $x^2>4t k^k$ for all sufficiently large widths. Indeed $x>tD/2$, $D\ge(k/2)^{k/2-1}$, and the positional construction gives $t\ge k^{(1/4-o(1))k}$. This proves the claimed inequality.

## A homogeneous exceptional branch is impossible

Assume in addition that the subtree is homogeneous, with ordinary numerator degree $a$. If $n\le k-1$, a late active hit is impossible when $a>m$. This applies to every nested homogeneous branch with a constant numerator and a denominator retaining its ordinary degree, including the dense copies of the twelve-input obstruction once their numerator degree exceeds $m$.

Indeed its homogeneous weight is $a-q$ and its growth exponent is $\delta=-q$. In the simultaneous bounds of the [homogeneous scaling argument](Scaling.md) its lower slack is

```math
L=n+q-2a.
```

Yet $q\le u+1$ and $n+u\le k$, so $L ≤ 1$ when $a>m$. At $L=0$ the expression is a product of constant blocks and extra literals, forcing $\delta\ge0$, hence $q=0$, incompatible with $2a>n$. At $L=1$ the classification gives $\delta\ge-1$, hence $q ≤ 1$. Then $L=n+q-2a\le0$, again impossible.

Here the homogeneous subtree is taken without identically zero additive summands, which can be deleted before applying the argument. Its external context need not be homogeneous.

## Explicit estimate for the twelve-input obstruction

Take any $r ≥ 1$ disjoint translated and dilated copies, with steps $h_i$, combined by multiplication. The resulting subtree has

```math
C=362880^r\prod_i h_i^7,\qquad Q(X)=\prod_{j\in J}(X+j),\qquad |J|=8r.
```

In a window of width $k$ we have $k ≥ 39$ and $h_i\le k/38$. Thus $C<(10^{-5} k^7)^r$ because $362880/38^7<10^{-5}$. In fact this subtree cannot be active in a late hit whenever $u\le8r-1$, at any width.

The direct bound $Q(x)\ge x^{8r}$ gives $x^{8r-u}\le2t C$, with $(1+k/x)^u<2$ since $x>tD-m>100k^2$.

* If $u=8r-1$, then $k\ge20r-1$ and $D\ge(k/2)^{10r-1}>4C$. The last inequality follows from $k^{3r-1}>4\cdot10^{-5r}2^{10r-1}$ for $k ≥ 39$. This contradicts $x>tD/2$.
* Otherwise $u\le8r-2$ and $k\ge12r$, so $D^2\ge(k/2)^{12r-2}>8C$. Indeed $k^{5r-2}>8\cdot10^{-5r}2^{12r-2}$ for $k ≥ 39$. This contradicts $x^2>t^2D^2/4$.

## A second test when the denominator splits

When $Q$ is a product of distinct input factors and $|C|\le(k/2)^q$, no homogeneity is needed. A late active hit requires

```math
u\ge k/2-O(k/\log k).
```

This includes arbitrary products of the twelve-input examples, for which $C<(k/2)^q$ holds directly.

Write $Q=\prod_{j\in J}(X+j)$, $H=AQ-CB$. We may take the witness on a minimal support with all values nonzero at the hit. Then $H$ is not identically zero, since orienting the equation gives the original raw target equation up to sign, and $t$ is missing. Remove $Z=\lbrace j\in J:B(-j)=0\rbrace$ and put $s=q-|Z|$. For each of the $s$ other indices,

```math
x+j\mid C B(-j),\qquad x+j\le g_j t k^u,\qquad
g_j=\gcd(x+j,|C|).
```

The second bound uses the raw fraction bound at $-j$. For any prime $p$, at most $1+\lfloor(k-1)/p^a\rfloor$ of the $x+j$ are divisible by $p^a$. Sum this over $1\le a\le v_p(C)$ to obtain $\prod_j g_j\le |C|(k-1)!$. Thus

```math
(x/(t k^u))^s\le|C|(k-1)!\le k^{2k}.
```

Write $Q_0=\prod_{j\in Z}(X+j)$ and $H_\ast=H/Q_0$. This is an integer polynomial because $Q_0$ divides $B$. Center at $Y=X+\lfloor k/2\rfloor$ and use the sum of absolute coefficients weighted by $k^i$ in degree $i$. A literal has norm at most $3k/2$ and multiplication by a factor $X+j$ increases the norm by at least $k/2$ by the reverse triangle inequality. Hence

```math
\|H_*\|\le t(3k/2)^u\left((3k/2)^s+|C|(2/k)^{q-s}\right)
\le2t(3k/2)^{u+s}.
```

The positive integer $x+\lfloor k/2\rfloor$ divides the first nonzero coefficient of $H_\ast$ in $Y$. Thus $D<2(3k/2)^{u+s}$.

For completeness let $w=k/2-u$. The last bound forces $w\le s+O(k/\log k)$ since $\log D=(k/2)\log k-O(k)$. The preceding gcd bound gives $s(w-O(k/\log k))\le2k$ using $x>tD/2$. Consequently $w\le O(k/\log k)+\sqrt{2k}$ as claimed.
