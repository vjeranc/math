# The geometry of moving the whole window

Take the four inputs $X,X+1,X+2,X+3$. Why does a difference of two products give a constant?

```math
X(X+3)-(X+1)(X+2)=-2.
```

Before choosing the offsets, label the inputs $y_0,y_1,y_2,y_3$. The same expression has the exact expansion

```math
y_0y_3-y_1y_2=y_0(y_3-y_2)-y_2(y_1-y_0).
```

Both differences are fixed under a common translation. Each term still has one moving factor. For consecutive offsets the two differences are equal, so even the linear terms cancel. Swap offsets 0 and 1 and the result becomes $2X+3$.

There are two distinct reasons for the degree to fall. The quadratic terms cancel for **every** list of offsets. The linear terms cancel on the particular equation $y_3-y_2=y_1-y_0$. This distinction is the point of the construction below.

These are mathematical arguments and exact test programs. The [Lean results](README.md) cover the numerical matching bound and its application to one varying input. The [interval construction](../../../../../Math/RationalExpressions/Consecutive/Interval.lean) is also formalized.

## The same geometry for all four operations

Represent an input by a column $(y_i,1)^T$. Moving the window by $X$ multiplies every column by the same matrix

```math
T_X=\begin{pmatrix}1&X\\0&1\end{pmatrix}.
```

Each node combines its two columns by a bilinear map. Before cancellation, the rules on $(a,b)^T,(c,d)^T$ give

```math
(ad\pm bc,bd)^T,\qquad (ac,bd)^T,\qquad (ad,bc)^T.
```

The final test is the linear form $H=P-tQ$. Keep a separate list of nonzero requirements for every division. A zero of $H$ is a candidate until these requirements have been checked. The extra factors used to store division failures in the Lean [stabilization proof](../../../../../Math/RationalExpressions/Consecutive/Stabilization.lean) must be left out of the bilinear rules here.

Because the two children have disjoint labels, the final polynomial has degree at most one in **each** independent label. This property is called multiaffinity. The determinant of the columns for $j,i$ is $y_j-y_i$, unchanged by $T_X$ because its determinant is one. The one-variable fractional linear maps along paths, the two-variable matrices and the disjoint differences all come from these same columns.

Write $D=\sum_i\partial/\partial y_i$. Translation has the finite Taylor expansion

```math
H(y+X\mathbf 1)=\sum_{a\ge0} X^a D^aH(y)/a!.
```

Call the degree in $X$ with the $y_i$ independent the **generic translation degree**. The first coefficient to inspect at a specific list of offsets $b$ is $D^hH(b)/h!$, where $h$ is that degree. If it vanishes, continue downwards. This tests each additional cancellation exactly.

## A matching basis for every degree

A known theorem of [Filmus and Mossel, Lemma 3.7](https://arxiv.org/pdf/1507.02713#page=9) says that the multiaffine polynomials satisfying $DH=0$ are spanned by products of disjoint differences. In homogeneous coordinates this is related to the [invariants of a simultaneous shear](https://arxiv.org/abs/0804.2933). Here is a direct construction that keeps track of every degree, works over integer coefficients, and needs no choice of orthogonal basis.

**Theorem.** A multiaffine polynomial has generic translation degree at most $h$ exactly when it is a linear combination of terms

```math
\prod_{(i,j)\in M}(y_j-y_i)\prod_{a\in U}y_a,\qquad |U|\le h,
```

where no index occurs twice in any one term. With integer input coefficients all coefficients in this representation can be integers.

**Construction.** Number the variables from zero. For every subset $S$ scan the positions from left to right. Keep a stack of available indices.

- Outside $S$, push the index.
- Inside $S$, pair the index with the most recently pushed available index and remove that index. If the stack is empty, mark the current index as free.

Use these pairs and free positions for the displayed product $B_S$. Unused positions contribute 1. Order ordinary squarefree monomials by the integer $\sum_{i\in S}2^i$. In $B_S$ the largest monomial is precisely $\prod_{i\in S}y_i$ with coefficient 1. Choosing a left endpoint in any difference reduces the integer. Thus these $2^k$ products form a unit triangular basis. Subtract the largest remaining monomial's coefficient times its basis product and repeat.

**Why the largest free count is exact.** Suppose $B_S$ has $u$ free positions. Its coefficient of $X^u$ is the product of its differences alone. The largest monomial in this product records the set $J$ of right endpoints. For fixed $u$, $J$ determines $S$. To see this, scan from the right, stack the right endpoints and match each to the first available earlier position, using the most recently stacked right endpoint first. This reverses the original pairing. Indeed the pairs are nested or disjoint and no unmatched position lies inside a pair. The remaining free ones precede all remaining unused zeros, since a prior unmatched zero would have been available for pairing. Take the first $u$ remaining positions as free.

So the top coefficients for a fixed free count have distinct largest monomials and are linearly independent. They cannot cancel as polynomials in the independent offsets. The triangular expansion therefore gives the exact generic degree by taking the largest number of free positions with a nonzero coefficient. The converse follows by translating each term.

In particular, for a polynomial of generic degree $h$, every original monomial has ordinary degree at most $\lfloor(k+h)/2\rfloor$. A term using $r$ pairs and $u$ free inputs has degree $r+u$ and uses $2r+u$ slots. This is the origin of the half-width scale in this argument.

## Detecting a degree drop by swaps

There is a quantitative difference between a structural cancellation and a special one. Let $G=D^hH/h!$ for a nonzero $H$ of generic degree $h$. Then $G ≠ 0$ and $DG=0$. Let $r$ be the ordinary total degree of $G$. The construction gives $r\le\lfloor(k-h)/2\rfloor$, using the $h$ free positions of each top term.

**For any list of distinct offsets, there are $r$ disjoint pairs of positions such that some subset of their swaps restores degree $h$.** In fact the same pairs work for every list. Consequently at least a fraction $2^{-r}$ of the permutations of any distinct list retain degree $h$.

For the proof use the ordinary dot product of coefficient vectors of squarefree monomials. The homogeneous part of $G$ of degree $r$ is a nonzero linear combination of products of $r$ differences. It has nonzero dot product with at least one such product $B_M$, since otherwise it would be orthogonal to itself. For the transposition $\tau_{ij}$ of two labels,

```math
\prod_{(i,j)\in M}(1-\tau_{ij})G=\langle G,B_M\rangle B_M.
```

Indeed every surviving monomial must choose exactly one endpoint from every pair. On distinct offsets the right side is nonzero. The left side is an alternating sum of $2^r$ evaluations, so one is nonzero. The swaps partition the permutations into orbits of size $2^r$, which proves the fraction bound. For $r=0$ the leading coefficient is already a nonzero constant.

This is a diagnostic. Our original problem allows every ordering, so the exceptional orderings still count.

## What this proves about the cutoff

The expansion is linear algebra. A combination of matching terms can reuse a label **across** terms and its coefficients need not be small. One cannot apply the bound for a single product to the entire sum. The following results use the actual tree structure.

1. [Affine rational functions](Affine.md). At every width $k ≥ 11$, for any missing identity $t$, the exact last start among trees satisfying $D^2(P/Q)=0$ is $t(k-m)^m-m$, where $m=\lfloor(k-1)/2\rfloor$. This includes every tree with the property even when many inputs still move.
2. [Affine target equations](Degree.md). For a missing identity $t$ at $k ≥ 4$, generic degree at most one of $P-tQ$ forces **both** $P,Q$ to have generic degree at most one. A linear denominator is still possible. Thus a linear equation need not be an affine rational function.
3. [One extra factor per four inputs](Support.md). After regrouping opposite literals into differences, let $u$ count the remaining moving literals. If the target equation has generic degree $g$, no monomial uses more than $g+\lfloor u/4\rfloor$ of them. For all sufficiently large widths a late root with **no** further degree loss can leave at most eight moving literals. If $k,u$ both tend to infinity along hypothetical late roots, specialization must lose at least $(1/4-o(1))u$ degrees.

For the full grammar we still need bounds on the **size** of the terms after specialization, including exceptional cancellations. The [root estimates](../Stabilization/RootBounds.md) work directly with the specialized degree and also cover illegal divisions. A specific remaining case is a large generic degree collapsing to a small positive one on consecutive offsets.

## Reproducing the calculations

Run from this directory with Python 3.10 or later.

~~~sh
python3 scripts/translation.py
python3 scripts/degree.py
python3 scripts/support.py
~~~

[translation.py](scripts/translation.py) builds the integral basis, recovers its leading form and selects the swaps. Its explicit expansion can be exponential. [degree.py](scripts/degree.py) obtains the generic numerator and denominator degrees and the leading coefficient when constant, with one traversal of the original tree. It only expands examples in its self-test. A label-dependent leading coefficient can vanish at specific offsets, so this traversal alone cannot certify exclusions on the consecutive window.

[support.py](scripts/support.py) regroups signed sums, checks the monomial bound, and computes the minimum additional degree loss required for a late root at a specified width.
