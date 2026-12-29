# Many denominator factors of the same shapes

Consider a signed sum of disjoint rational expressions $A_i/B_i$. Each pair may come from an arbitrarily nested tree. For example, the denominators can contain translates of $X^3-2$ as in the [five-input fractions](Nested.md), as well as linear and quadratic factors. The argument below concerns sufficiently large widths. It is outside Lean.

We test the first missing identity $t$ in the full grammar. A late hit means a legal value $t$ at an integer $x>tD-m$, where $m=\lfloor(k-1)/2\rfloor$ and $D=(k-m)^m$. The positional identities give $\log_k t\ge k/4-o(k)$ and therefore $\log_k x\ge 3k/4-o(k)$.

## A sufficient condition

Write $a_i,b_i$ for the ordinary degrees in distinct labels of the uncanceled numerator and denominator. In each specialized denominator select a product $S_i$ of monic irreducible integer factors. All selected factors must be distinct across the entire list. Each is of the form $G(X+j)$ from a fixed finite collection of polynomials $G$ and integer shifts $|j|\le Ck$ for a fixed $C$. Unselected factors are unrestricted. Write

```math
 q_i=\deg S_i,\qquad q=\sum_i q_i,\qquad
 b=\sum_i b_i,\qquad e=b-q,
```


```math
 W=e+\max_i(a_i-b_i),\qquad
 Z=e+\max_i(a_i-b_i+q_i).
```

For any fixed $\epsilon>0$, the following conditions exclude late hits for all sufficiently large $k$.

```math
 e\le(1/4-\epsilon)k,\qquad
 W\le(1/2-\epsilon)k,\qquad
 Z\le(3/4-\epsilon)k. \qquad\text{(1)}
```

In particular, if the selected factors account for every ordinary denominator degree and each term uses at most $(1/2-\epsilon)k$ inputs, all three conditions hold. There is no bound on the number of terms.

## Why enough factors survive

Put $Q=\prod_i B_i$, $P=\sum_i\pm A_i\prod_{j\ne i}B_j$, $H=P-tQ$ and $h=\deg H$. At a late hit $H$ is nonzero and $h ≥ 1$. The ordinary degree of $P$ is at most $q+W$. By the [general root bound](../Stabilization/RootBounds.md) and [central evaluation test](../MatchedInputs/Entropy.md#9-how-much-cancellation-could-still-matter),

```math
 h\le k/2,\qquad
 q+e\ge k/2+h/2-o(k)
 \quad\text{or}\quad
 q+W\ge 3k/4+h/2-o(k).
```

In either case (1) gives $q-h\ge\epsilon k-o(k)$. Drop selected factors dividing $H$. Their total degree is at most $h$ by distinctness and irreducibility. The retained factors therefore have total degree $R$ at least a fixed positive fraction of $k$.

## Why the product bound is small

At a retained factor $G$ in $S_i$, reduce the equation to

```math
 H\equiv \left(\prod_{j\ne i} S_j\right)
 \left(\pm A_i\prod_{j\ne i} B_j/S_j\right)\pmod G.
```

In the second parenthesis the product means $\prod_{j\ne i}(B_j/S_j)$. Both resultants are nonzero by the choice of retained factors.

A single integer $M$ with $\log M=O(k\log k)$ suffices for both common multiples in the [product theorem](README.md). Take the product of all nonzero absolute resultants

```math
 |\mathrm{Res}(G_1(X),G_2(X+j))|,\qquad |j|\le2Ck
```

over the fixed ordered pairs of shapes and integer shifts. There are $O(k)$ entries of size polynomial in $k$. After translating one row to its original shape, no pair of second shape and relative shift occurs twice in that row. Thus every row divides $M$, including rows formed with only a subset of the other factors.

All roots $\gamma$ of the selected factors have $|\gamma|\le C'k$ for a fixed $C'$. The [scaled height](AnySubtree.md) satisfies $M_k(A_i)\le\exp(O(n_i)) k^{a_i}$ and $M_k(B_i)\le\exp(O(n_i)) k^{b_i}$ when term $i$ has $n_i$ inputs. Removing $S_i$ divides this last bound by at least $k^{q_i}$ by multiplicativity. Since $\sum_i n_i\le k$, the magnitude of the second parenthesis at any such $\gamma$ is at most

```math
 \exp(O(k)) k^{a_i+\sum_{j\ne i}(b_j-q_j)}\le \exp(O(k)) k^Z.
```

Indeed evaluation at radius $C'k$ costs a factor at most $(2\max(1,C'))^{\deg}$ beyond the scaled height. The product theorem, multiplying over all conjugates, gives

```math
 (x-C'k)^R\le M^2\exp(O(k)R)k^{ZR}.
```

Hence $\log_k x\le Z+o(k)$, contradicting (1).

## Placing the sum inside another tree

There is a second version for a subtree surrounded by arbitrary operations on $s$ further labels. Retain the same notation for the inner sum. Suppose selected factors of total degree at least $s+\epsilon k$ **do not divide $P$**, and

```math
 Z+s\le(1/2-\epsilon)k .
```

These conditions alone suffice for exclusion. The outer equation is $H=UP+VQ$ with $\deg U,\deg V\le s$. If $U=0$, a hit requires $V(x)=0$ for a nonzero polynomial of coefficient sum at most $2t(2k)^s$, which is too small since $Z ≥ 0$. Otherwise at most $s$ further degrees divide $U$. For the remaining factors the same reduction acquires one extra factor $U$ in the second parenthesis. As in the [cubic calculation](Nested.md), $|U(\gamma)|\le t\exp(O(k))k^s$. The product bound gives $\log_k(x/t)\le Z+s+o(k)$, contradicting $\log_k(x/t)\ge k/2-o(k)$.

This version works even when both components of the sum use many of the same inputs. Its extra hypothesis prevents the useful denominator factors from already having canceled inside the sum.

## From exclusions to an exact cutoff

Here is one rule allowing nested fractions for which the preceding arguments give an exact cutoff. Fix $0<\epsilon<1/4$ and the collection of shapes and shift bound above. Allow any of the following trees.

1. A signed sum of disjoint polynomial quotients, including a single polynomial or quotient.
2. A signed sum of disjoint nested fractions satisfying (1), with each term using at most $(1/2-\epsilon)k$ inputs.
3. An arbitrary surrounding tree as in the preceding section, satisfying its two hypotheses, again with each inner term using at most $(1/2-\epsilon)k$ inputs.

Let $t$ be the first missing nonnegative identity **for this rule**. For all sufficiently large $k$, the permanent cutoff is exactly

```math
 1+t(k-m)^m-m,\qquad m=\lfloor(k-1)/2\rfloor.
```

Indeed the first class includes the positional identities, the constants $(k-m)^g\pm1$ for $1\le g<m$ used in the central evaluation argument, and the witness at $tD-m$. The [polynomial quotient proof](../MatchedInputs/AlgebraicPoles.md) applies to that class. In the other two arguments, missingness was used to ensure a nonzero target polynomial for a defined hit, to bound $t$ below and to exclude the stated constants. These facts hold for the present $t$ as well.

It remains to show that smaller identities stay legal. In the first class this follows from the [polynomial divisor bound](../MatchedInputs/Quotients.md). In the second and third classes, every divisor inside a term, or in a branch disjoint from the sum, uses at most $(1/2-\epsilon)k$ inputs. Indeed $s\le(1/2-\epsilon)k$ in the third class. Its nonzero raw numerator has coefficient sum at most $(2k)^{(1/2-\epsilon)k}$ by the fraction rules. Its integer roots have magnitude at most that bound, smaller than $D/2$ for large $k$.

Finally a divisor containing the entire sum in the third class has raw numerator $UP+VQ$ with at most $s$ outside labels. For an identity legal somewhere this polynomial is nonzero. Apply the preceding section's outer argument to this polynomial with target zero. The same coefficient estimates hold with a factor 2 in place of $t$. If $U=0$ the small bound on $V$ suffices. Otherwise the surviving probes give $\log_k x\le Z+s+o(k)$ for a late zero, which is impossible. This covers every division guard, including divisions whose factors disappear from the final denominator.

The proof gives no explicit starting width for this union. It also works if either of the last two classes is omitted.
