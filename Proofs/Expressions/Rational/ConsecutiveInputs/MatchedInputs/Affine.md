# Trees that are affine under a common translation

Take a tree on distinct input positions $i$ from $0,\ldots,k-1$ using the four arithmetic operations. First regard its leaves $y_i$ as **independent variables**. Write $f$ for its rational function and put

```math
D=\sum_i\frac{\partial}{\partial y_i}.
```

The condition $D^2f=0$ means that $f(y_i+z)$ is a polynomial of degree at most one in the common shift $z$, with rational functions of the $y_i$ as coefficients. This follows by differentiating twice in $z$ over a field of characteristic zero. It requires the affine property for every choice of initial offsets as a rational identity. Checking only $y_i=i$ would be weaker.

For example, $y_0y_5-y_1y_2$ satisfies the condition. The quadratic terms in $z$ cancel for all offsets. The slope $y_0+y_5-y_1-y_2$ is itself variable.

**Theorem.** Set $k ≥ 11$, $m=\lfloor(k-1)/2\rfloor$, $d=k-m$, $Z=d^m$. Take a positive integer $t$ that is missing as a constant identity on the consecutive window. Suppose $D^2 f=0$. If the original tree is legal and equals $t$ at $y_i=x+i$ for a real $x ≥ 0$, then

```math
x\le tZ-m.
```

This is sharp within the class, since the following tree has $D^2f=0$ and attains equality.

```math
\frac{y_m}{\prod_{i=0}^{m-1}(y_{i+d}-y_i)}
```

The proof uses the [one-input](README.md) and [two-input](TwoInputs.md) bounds for trees built from disjoint differences and at most two other literals. The reduction and estimates below are mathematical arguments outside Lean.

## Which trees are invariant?

Every subtree is nonzero and depends on each of its leaves as a rational function. Induct on the tree, differentiating with respect to a variable from one child. The other child is independent of it and represents a nonzero rational function. This also guarantees that the two child functions have genuinely separate variable sets.

First suppose $Df=c$ is a rational constant. At a sum or difference $g\pm h$, both $Dg$ and $Dh$ must be constants, since they depend on disjoint variables. At a product or quotient $f=g h^\epsilon$, with $\epsilon=\pm1$, we have

```math
\frac{Dg}{g}+\epsilon\frac{Dh}{h}=c g^{-1} h^{-\epsilon}.
```

A mixed partial derivative, once in each variable set, vanishes on the left. On the right it is nonzero if $c ≠ 0$. Thus $c=0$. Now each logarithmic derivative on the left is constant by separation. A rational function of $z$ has logarithmic derivative tending to zero at infinity, so both constants vanish. Consequently $Dg=Dh=0$.

Flattening the additions and subtractions therefore writes every $Df=c$ tree as a signed sum of literals and invariant subtrees. The signed count of the literals is $c$. Pair off opposite signs into differences. In particular **$Df=0$ holds exactly for trees that can be rewritten as arithmetic expressions on disjoint differences**. For the forward direction, repeat the construction inside each invariant product or quotient encountered during flattening. For the reverse direction, all differences are invariant. If $c ≠ 0$, precisely $|c|$ unpaired literals remain beside the invariant expressions. We call such an expression a linear block.

These rewrites use ordinary binary operations. A paired positive and negative literal produces a positive summand given by their difference. Any regrouped signed sum has a positive first summand available, since its original leftmost summand was positive. Reordering additions and replacing invariant subtrees in this fashion preserve legality wherever the original tree was legal.

We will also need the fact that $D(1/f)$ cannot be a nonzero constant $c$. Indeed $Df=-cf^2$. At a leaf this is impossible. At a sum or difference, a mixed partial derivative vanishes on the left and is nonzero on the right. At a product or quotient divide by $f$ first and use the same mixed derivative argument.

## How quadratic terms can occur

Shift all variables by $z$ and take fractions over $K=\mathbb Q(y_i:i\text{ used})$. Raw numerators and denominators remain coprime in $K[z]$. Before shifting this follows by induction in the polynomial ring in the leaves. Distinct children have disjoint variable sets. In a sum $P_1Q_2\pm Q_1P_2$ no factor of $Q_1$ or $Q_2$ can divide the numerator. The product and quotient rules follow from the same coprimality. Shifting is a polynomial automorphism after adjoining $z$, and localization to $K[z]$ preserves coprimality. In particular, if a product of two factors from disjoint children is a shift-polynomial, both factors are shift-polynomials, including when a factor is the reciprocal of a child.

Consider a direct tree with $D^2f$ constant. A sum or difference again has children with constant second derivatives by separation. At a product or quotient the two factors are shift-polynomials whose degrees add to at most two.

* When $D^2f\ne0$, the leading coefficient in $z$ is a nonzero rational constant. Both leading coefficients must be constant by independence. Neither factor can have degree zero, since it would then be a constant function. Both have degree one with constant nonzero slopes. The reciprocal observation rules out a quotient. This gives a product of two linear blocks.
* When $D^2f=0$, at least one factor is invariant. Thus the operation just multiplies or divides an affine expression by an invariant, allowing for the moment an affine reciprocal $1/h$.

Affine reciprocals require no extra kind of block. Suppose $1/h$ has shift-degree one. The reduced numerator of $h$ has degree zero in $z$ and its denominator degree one. A top sum or difference in $h$ is impossible. Indeed the denominator degrees of its children add to one, so one child is a shift-polynomial. Its entire polynomial part would have to cancel the polynomial part of the other child since $h$ tends to zero as $z$ tends to infinity. The constant coefficient of the former is the child function itself, which is nonconstant and independent of the other child. At a product or quotient, $1/h$ is again a product of two shift-polynomials on disjoint variables, one invariant and one affine. Continue recursively on the smaller affine factor if it is still a reciprocal. An invariant reciprocal merely divides the affine expression by the corresponding invariant. All inversions in this process have nonzero denominators at the given hit, since inverting a nonzero product or quotient requires its two factors to be nonzero there.

This proves a decomposition of $D^2f=0$ trees into invariant expressions, linear blocks, products of two linear blocks, additions and subtractions, and multiplication or division of an affine expression by an invariant. All leaves are still used once. Any quadratic product that occurs must be accompanied by at least one other quadratic product. Indeed a nonzero constant second derivative can only be canceled at an addition or subtraction. The invariant rescalings in the decomposition act only on already affine subtrees. We collapse every invariant subtree to differences, so no additional terms from inside these subtrees need to be counted.

## Estimating the intercept

Now specialize to $y_i=X+i$. Let $u$ count the remaining literal leaves and $r$ count the disjoint differences, with $2r+u\le k$. Write $\ell$ for their positive lengths, $h=(k-1)/2$ for the center, and

```math
B=\prod_{\text{pairs}}\max(2,\ell).
```

For any subtree take $B$ over just its own pairs. Each invariant expression on pairs has an integer numerator and denominator with absolute values bounded by $B$ and $B/2$ respectively. For sums the two cross products cost at most half the product bound each. Products and quotients satisfy the same inequalities directly.

Use raw fractions $P(X)/Q$ for the decomposition. All denominators are nonzero integers independent of $X$ and all numerators lie in $\mathbb Z[X]$. For a linear block on $a ≥ 1$ remaining literals,

```math
|Q|\le B,\qquad |P(-h)|\le a h B.
```

Indeed each centered literal has size at most $h$. Adding two expressions on nonempty literal sets adds their bounds after normalization by $B$. Adding an invariant to an expression with normalized bound $M ≥ 2$ costs at most $M/2+1\le M$. Multiplying or dividing by an invariant never increases the normalized bound. The same rules prove $|Q|\le B$ throughout.

Let $w$ be the number of linear literals outside quadratic products, and let $(a_j,b_j)$ count the literals in the two linear blocks of each quadratic product. We have

```math
u=w+\sum_j(a_j+b_j),\qquad
|P(-h)|\le B E,\qquad
E=w h+h^2\sum_j a_j b_j.
```

In fact multiplication at a quadratic product multiplies the normalized intercept bounds, and the other operations obey the rules just proved. For $u=3,4$ we have $E\le2h^2$. There are either no quadratic products or exactly two, each using two literals. For $u ≥ 5$ we have $E\le \lfloor u^2/4\rfloor h^2$. To see this, set $a=\sum_j a_j$ and $b=\sum_j b_j$. If there are products then $a,b\ge1$, so $E/h^2\le w+ab\le (a+w)b$. Without products $u/h\le\lfloor u^2/4\rfloor$ directly.

As the full expression is affine, $P(X)=AX+B_0$ with integral $A,B_0$. The hit implies $A ≠ 0$, since otherwise the tree would give a constant identity $t$. Thus

```math
x+h\le |A|(x+h)=|tQ-P(-h)|\le(t+E)B.
```

## Comparing with the sharp bound

The cases $u=1,2$ follow from the one- and two-input results. If $u=0$ the expression is invariant and cannot hit the missing identity. Suppose $u ≥ 3$ and put $s=m-r\ge1$.

The [Lean interval theorem](../../../../../Math/RationalExpressions/Consecutive/Interval.lean) proves that all positive integers through $\lfloor k^2/4\rfloor$ are sums of disjoint differences. Indeed single differences give the interval through $k-1$. Add the outermost difference to any sum from the interior window and use $k-1+\lfloor(k-2)^2/4\rfloor=\lfloor k^2/4\rfloor$. The base cases $k=1,2$ are immediate. In particular $t>h^2$.

Let $W_j=(k-j)^j$. A product of $j$ disjoint lengths is at most $W_j$ by the matching bound. Also $B\le W_r$ since, for $j$ of the $r$ lengths at least two, $B\le2^{r-j}W_j$ and the successive ratios $W_i/W_{i-1}$ through $m$ exceed 2. More precisely $\log W_i$ is concave in $i$, and

```math
W_m/W_{m-1}=d(1+1/d)^{-(m-1)}
```

exceeds 3 at odd widths and 4 at even widths for $k ≥ 11$. This follows by checking $m=5$ at each parity and differentiating the logarithm with respect to $m$ using $d=m+1$ or $d=m+2$ and $1/d>\log(1+1/d)$.

If $u=3,4$ then $t+E<3t$ and $Z/W_r>3^s$. For $u ≥ 5$ we have $s ≥ 2$. At odd widths $u\le2s+1$, so

```math
1+\lfloor u^2/4\rfloor\le 1+s(s+1)<3^s<Z/W_r.
```

At even widths $u\le2s+2$, so

```math
1+\lfloor u^2/4\rfloor\le 1+(s+1)^2<4^s<Z/W_r.
```

The two elementary exponential inequalities follow by induction from $s=2$. In all cases $x+h<tZ$. Since $h ≥ m$, this gives the claimed bound.
