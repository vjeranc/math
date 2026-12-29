# A linear target equation forces a low-degree denominator

Let a read-once expression use a nonempty subset of $k ≥ 4$ distinct labels, each at most once, with $+,-,\times,/$ and no scalar leaves. Start each leaf with the pair $(z+y_i,1)$, where the $y_i$ are **independent indeterminates**. Combine the raw pairs $(a,b),(c,d)$ by

```math
(ad\pm bc,bd),\qquad (ac,bd),\qquad (ad,bc)
```

without cancelling any factors. Write $(P,Q)$ for the final pair, $f=P/Q$, and $p=\deg_z P$, $q=\deg_z Q$ over $K=\mathbb Q(y_0,\ldots,y_{k-1})$. Every subtree depends nontrivially on each of its leaves. Indeed the leaf is nonconstant, and every operation with a nonzero expression on disjoint variables is an invertible fractional linear map of its other argument. In particular every raw component and every denominator encountered is nonzero as a polynomial.

**Claim.** For $t\in\mathbb Q$ with $|t|>\lfloor k^2/4\rfloor$,

```math
\deg_z(P-tQ)\le1\quad\Longrightarrow\quad p\le1,\quad q\le1.
```

The [interval theorem](../../../../../Math/RationalExpressions/Consecutive/Interval.lean) puts every missing nonnegative identity above this threshold. This concerns the raw equation before specializing the offsets. An accidental degree drop at $y_i=i$ alone does not satisfy the hypothesis.

## 1. A constant leading coefficient has a nonconstant next coefficient

For a subtree $F$ write its Laurent expansion at infinity as

```math
F=z^e\bigl(a+b/z+O(z^{-2})\bigr),\qquad a\in K^\times,\quad b\in K.
```

We show by induction that if $a$ is constant in the offsets then $b$ is nonconstant. All sums, differences, products and quotients below involve disjoint sets of offsets. In particular a sum or difference of nonconstant functions on the two sides cannot be constant. Likewise, a product or quotient of two nonzero functions on the two sides is constant only if each factor is constant. These facts follow because the two rational function fields intersect in $\mathbb Q$.

A leaf has $a=1$, $b=y_i$. For multiplication or division, a constant leading coefficient requires both child leading coefficients to be constant. The new relative correction $b/a$ is the sum or difference of the two relative corrections $b_i/a_i$. Both are nonconstant by induction, so the result is nonconstant.

For addition or subtraction, if the exponents differ, the larger exponent determines $a$ up to sign. Its nonconstant correction survives since the smaller side can only add a function of disjoint variables. If the exponents agree and the leading terms survive, a constant $a$ requires both child leading coefficients to be constant. The next term is again nonconstant. Finally, if the leading terms cancel, their coefficients were equal up to sign and therefore individually constant. The next coefficient is a signed sum of nonconstant functions on disjoint variables. It is nonconstant, hence nonzero, and becomes the leading coefficient. In particular this cancellation can never produce a constant leading coefficient.

Now suppose $q ≥ 2$ and $\deg_z(P-tQ)\le1$. Then $p=q$ and

```math
f=t+O(z^{1-q}).
```

The result just proved forces the coefficient of $1/z$ to be nonzero. Thus $q=p=2$ is the only remaining possibility.

## 2. A homogeneous expression for the leading coefficient

Whenever a subtree has constant leading coefficient $a$, one can prune it to a signed read-once expression with raw pair $(U,V)$ in independent leaf symbols $Y_i$. Both polynomials are homogeneous of respective degrees $\alpha,\beta$, with

```math
\alpha\le p,\qquad \beta\le q,\qquad
\alpha-\beta=p-q=e,\qquad
U(\mathbf1)/V(\mathbf1)=a,
```

where $p,q$ refer to that subtree and both evaluations are nonzero. Signs can be placed on numerators. They do not affect the degree or support argument below.

For a leaf take $(Y_i,1)$. For products and quotients retain both pruned children and apply the same raw rule. For addition or subtraction with unequal exponents retain only the dominant child, with its sign. This never increases either degree, since the raw denominator is $Q_1Q_2$ and the dominant numerator term has degree $p_i+q_j$. If the exponents agree, Section 1 shows that a constant leading coefficient excludes cancellation and forces both child leading coefficients to be constant. Retain both pruned children. The two numerator terms have equal degree because $\alpha_1-\beta_1=\alpha_2-\beta_2$. Their evaluations at ones do not cancel. This proves all assertions by induction.

In such a homogeneous expression every numerator has degree at least one, since a leaf numerator has degree one and the raw rules preserve this lower bound. If both root degrees are at most two, all component degrees throughout the pruned tree are at most two. Indeed each child degree appears as a summand of a parent degree, using the equal degrees of the two numerator terms at an addition.

## 3. Quadratic supports are bipartite

Every monomial is squarefree with coefficient $+1$ or $-1$, and the numerator and denominator have disjoint monomial supports. This is true at a leaf. In each raw rule, the product factors live on disjoint label sets, so restrictions to the two sets identify both child monomials. The distinct choices of numerator or denominator on either side cannot collide by induction.

For every degree-two component draw an edge $ij$ for each monomial $Y_iY_j$. We prove by induction that its graph is bipartite. If the opposite component has degree one, its support can be placed entirely in one color class of this graph.

* For a product or quotient each component is a product of two child components. A quadratic comes either from two linear factors, giving edges across the split, or from a quadratic and a degree-zero factor, inheriting the child's graph. In the first case any opposite linear component has its support on just one side of the split. In the second case its support is either inherited from the opposite component of the same child or lies entirely on isolated vertices of the other child.
* For addition or subtraction the degrees satisfy $\alpha=\alpha_1+\beta_2=\alpha_2+\beta_1$ and $\beta=\beta_1+\beta_2$. If $\beta=0$ a quadratic numerator is the disjoint union of the two child graphs.
* If $\beta=1$ and $\alpha=2$, relabel so $\beta_1=0$ and $\beta_2=1$. Then $\alpha_1=1$, $\alpha_2=2$. The support of $V_2$ lies in one color class of the graph of $U_2$. Put the support of $U_1$ in the opposite class. The new edges from $U_1V_2$ cross the classes, and the denominator $V_1V_2$ still has its support in the first class.
* If $\beta=2$, both $\beta_i$ must equal one, since $\alpha_i\ge1$ and $\alpha\le2$. Thus $\alpha_1=\alpha_2=1$ and both quadratic graphs have all edges across the split.

A bipartite graph on at most $k$ vertices has at most $\lfloor k^2/4\rfloor$ edges. Hence a quadratic numerator has $|U(\mathbf1)|\le\lfloor k^2/4\rfloor$. A linear numerator satisfies the same bound since $k\le\lfloor k^2/4\rfloor$ for $k ≥ 4$. The nonzero integer $V(\mathbf1)$ has absolute value at least one. Applying Section 2 to $p=q=2$ gives $|t|\le\lfloor k^2/4\rfloor$, a contradiction. This proves the claim.

The conclusion still permits a linear denominator. For example $f=(z+y_1)/(z+y_2)$ has a linear target equation for every $t$ and need not be affine as a rational function. The claim does not require the target to be the first missing identity, only the stated size bound.

## Computing the degrees without expanding

Section 1 gives a recurrence using one visit per tree node. Keep $(p,q,a)$, recording a rational number for a constant leading coefficient and a single symbol $\ast$ for a nonconstant one. The leaf record is $(1,0,1)$.

For multiplication and division add the raw degrees in the corresponding numerator and denominator products. Combine the two leading coefficients as usual, propagating $\ast$ if either child has it. For addition and subtraction set $q=q_1+q_2$ and compare $p_1+q_2$ with $p_2+q_1$. The larger degree wins with the corresponding signed leading coefficient. On a tie use the signed sum, propagating $\ast$ whenever present. A zero sum of constants lowers the numerator degree by **exactly one** and the new leading coefficient is $\ast$.

For $t ≠ 0$ the degree of $P-tQ$ is $\max(p,q)$ unless $p=q$ and $a=t$, when it is $p-1$. The recurrence counts arithmetic operations. The cost of exact rational arithmetic depends on the bit lengths. The [implementation](scripts/degree.py) compares this result with exact [matching coordinates and derivatives](Translation.md).
