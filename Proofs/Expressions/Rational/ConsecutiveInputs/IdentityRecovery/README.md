# Why holes in constant identities cannot postpone the cutoff

[Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [Reconstruction](../../../../../Math/RationalExpressions/Consecutive/Recovery.lean)

**For every width from four onward, all the smaller numbers stay available from the proposed cutoff onward.** Only one exclusion remains. We have to show that the first missing identity itself cannot occur at a late start.

For example, with five inputs the recovery theorem applies whenever $x+2>3^2$, so already at $x=8$ every nonnegative integer identity can be realized. This does not mean the answer has stabilized. The value 7 can still occur at $x=61$.

## Recovering an identity at one start

Fix $k ≥ 4$, $m=\lfloor(k-1)/2\rfloor$, $d=k-m$, and a nonnegative integer $x$ with

```math
x+m>d^{\lfloor k/2\rfloor}.
```

Each label $i\in\lbrace 0,\ldots,k-1\rbrace$ represents $X+i$. A tree may use any nonempty subset of labels at most once each, with $+,-,\times,/$ and parentheses. Its domain records every division by zero, even when cancellation in the final rational function would hide the failure.

**Theorem.** Suppose a tree with nonempty domain represents the constant rational function $t ≥ 0$. The Lean statement takes $t$ to be an integer. At the given start $x$ there exists a legal expression for $t$ using a subset of the original labels.

The replacement may depend on $x$. The original tree itself may have a hole. To prove the theorem it is enough to reconstruct values at the given start.

## A subtree using at most half the labels

[Integer coefficient bound](../../../../../Math/RationalExpressions/Consecutive/CoefficientBudget.lean) · [Small-subtree proof](../../../../../Math/RationalExpressions/Consecutive/SmallTree.lean)

Center the variable by writing $Y=X+m$. Use the ordinary raw polynomial pair $(P,Q)$ over $\mathbb Z[Y]$, without cancellation. Write $\lVert P\rVert_1$ for the sum of absolute coefficients. On a subtree with $s$ labels,

```math
\|P\|_1\le d^s,\qquad 2\|Q\|_1\le d^s.
```

A leaf has numerator $Y+i-m$ of norm $1+|i-m|\le d$ and denominator one. At a node with child pairs $(A,B)$ and $(C,D)$, the arithmetic rules are

```math
(AD\pm BC,BD),\qquad (AC,BD),\qquad (AD,BC).
```

They preserve the estimates by submultiplicativity of the norm. Each cross product in the sum uses one denominator, so their two half-bounds add to the required bound.

A nonzero integer polynomial of norm at most $M$ has no real root larger than $\max(1,M)$. For positive degree $h$ the leading term at $y>M$ and $y>1$ has magnitude at least $y^h$, whereas all remaining terms together have magnitude at most $M y^{h-1}$. A nonzero constant cannot vanish.

Therefore whenever $s\le\lfloor k/2\rfloor$, every nonzero raw polynomial component remains nonzero at $Y=x+m$. This applies to every descendant too. In a tree with nonempty domain no divisor is identically zero, so every division in this small subtree is legal at $x$. Its value is zero only when its rational function vanishes identically.

The Lean grammar uses an extra factor in both components of a quotient to record every internal failure. The [small-tree proof](../../../../../../../src/math/Math/RationalExpressions/Consecutive/SmallTree.lean) keeps those extra factors separate from the budget. At a quotient the additional shared factor is the raw denominator of the right child times inherited factors. Each has already passed the same zero test. Including them in the coefficient bound would count the same labels more than once.

## Recovering the value using fewer labels

Call a rational function regular at $x$ if some representative $A/B$ has $B(x)\ne0$. Such a function has an unambiguous value at $x$, independent of the representative. Regular functions are closed under sums, differences and products, and a regular function with nonzero value has regular reciprocal.

We prove the stronger inductive statement that any subtree representing a regular rational function $F$ with $F(x)\ne0$ can realize $|F(x)|$ legally using a subset of its labels. Literals are immediate since $x+i\ge0$.

[Solving for the other child](../../../../../Math/RationalExpressions/Consecutive/Regular.lean) · [Reconstructing magnitudes](../../../../../Math/RationalExpressions/Consecutive/Magnitude.lean)

At a binary node at least one child has at most $\lfloor k/2\rfloor$ labels. Let its function be $S$. The small-subtree bound says $S$ is regular and either identically zero or nonzero at $x$. Denote the other child's function by $L$.

* At a sum or difference, solve for $L$ by taking a signed sum of $S$ and $F$. Thus $L$ is regular. If either operand has value zero, drop it and use the absolute value of the other operand. Otherwise recursively realize both magnitudes and add them or subtract the smaller from the larger, as dictated by the signs.
* At a product or quotient, $S$ cannot vanish identically, since the divisor is nonzero and $F(x)\ne0$. Therefore $S(x)\ne0$. Solving gives $L=F/S$, $L=FS$, or $L=S/F$. Each is regular and nonzero at $x$. Recursively realize both magnitudes and use the original product or quotient.

All recursive constructions use disjoint label subsets. In particular every new division has a nonzero denominator. This proves the theorem for $t>0$.

For an identically zero function, induct separately. A zero product has a zero factor. A zero quotient has a zero dividend. Retain the identically zero child in either case. At a zero sum or difference, if either child vanishes identically retain that child. Otherwise their functions agree up to sign, and the smaller subtree is regular and nonzero at $x$. Both therefore have the same nonzero magnitude there. Realize the two magnitudes and subtract. This also proves the same-subset conclusion for zero.

## Consequence for the proposed cutoff

Let $t$ be the first missing nonnegative identity. Then $t ≥ k$, since single differences realize $1$ through $k-1$, and $(X_1-X_0)-(X_3-X_2)$ realizes zero. Write $D=d^m$. At every start $x\ge1+tD-m$,

```math
x+m>tD\ge d^{\lfloor k/2\rfloor},
```

because $\lfloor k/2\rfloor\le m+1$ and $t\ge k\ge d$.

Consequently all targets below $t$ are attainable at every such start. Proving the proposed cutoff now reduces entirely to excluding hits of $t$ itself there. The divisors of smaller identities require no further large-root estimates.
