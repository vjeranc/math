# A quadratic bound at any cut of a rational tree

Choose **any** subtree and write its uncanceled fraction as $A/B$. If the other $s$ leaves are arranged in any order around it, the target polynomial has the form

```math
 H=UA+VB.
```

This follows by linearity in the pair supplied by the subtree, one operation at a time. We may interchange the roles of the two components and their coefficients. In particular we may test either component, even if it is reducible, has repeated roots, or shares factors with the other one.

Here is a consequence for a putative late hit of the first missing identity. Let $a,b$ be the ordinary degrees of $A,B$ in the independent labels. Suppose $B$ is nonzero and let $\ell=b-\deg_X B$ count the degrees it loses after the consecutive substitution. For any fixed $\epsilon>0$ the two inequalities

```math
 a+s\le (1/2-\epsilon)k,\qquad
 \ell\le\frac{(k/2-s)(k/2-s-a)}{k/2}-\epsilon k
 \qquad\text{(1)}
```

**rule out the hit for all sufficiently large widths**. In particular, if $a+s$ stays a fixed fraction below $k/2$, the other component must lose a positive fraction of the width in degree. No factorization assumption or restriction on the depth of the tree is needed.

For example, if the outside uses at most $0.1k$ labels and $a\le0.3k$, then losses of at most $0.07k$ in $B$ suffice for exclusion. The boundary in (1) is at least $0.08k$. These are asymptotic statements. The finite estimate behind them follows below. The proof is outside Lean.

## A finite bound

Write $F=UA$. Assume $k ≥ 4$, $t ≥ 1$, $H=F+VB\ne0$, $B ≠ 0$, $H(x)=0$ and $x>0$ an integer. All polynomials are integral, with degrees at most $k$ including the product $VB$. Set

```math
 M_k(P)=|c|\prod_{\gamma}\max(k,|\gamma|)
 \quad\text{for }P=c\prod_\gamma (X-\gamma),\qquad M_k(0)=0.
```

Choose any $f,v,e,d\ge0$ with

```math
 M_k(F)\le t k^f,\quad M_k(V)\le t k^v,\quad
 M_k(B)\le k^{\deg B+e},\quad \deg F\le d.
```

Use $d=0$ if $F=0$. Then

```math
 \boxed{\quad x\le 2^{k+1} t k^\lambda,\qquad
 \lambda=\frac{f+v+e+\sqrt{(f-v-e)^2+4de}}2 .\quad} \qquad\text{(2)}
```

The exponent is the larger root of $(z-f)(z-v-e)=de$. One inequality comes from the size of the whole equation. The other comes from divisibility at the roots of $B$ that remain after common factors are removed.

## Proof of (2)

The [height estimates](../MatchedInputs/AlgebraicPoles.md) give

```math
 M_k(P)\le \sum_j |P_j|k^j\le 2^{\deg P}M_k(P)
```

for nonzero $P$, where $P_j$ is its coefficient in degree $j$. The height is multiplicative, and integral factors have height at least one.

Put $z=\log_k(x/(2^{k+1}t))$. We may assume $z>\max(f,v+e)$, since otherwise (2) holds. Then $x>2k^{1+e}$. Every root of $B$ has modulus at most $k^{1+e}$ by the bound on $M_k(B)$ and integrality of its leading coefficient. Thus $B(x)\ne0$.

Remove the primitive polynomial gcd of $B$ and $F$ over the rationals, using Gauss's lemma. Write $B',F',H'$ for the integral polynomials after division by this gcd. We still have $H'(x)=0$ and $H'=F'+VB'$. Set $\delta=\deg B'$. We have $M_k(F')\le t k^f$ and $M_k(B')\le k^{\delta+e}$ since any removed factor of degree $g$ costs at least $k^g$. Hence

```math
 x\le M_k(H')\le 2^k t(k^f+k^{v+\delta+e}),\qquad
 \delta\ge z-v-e>0. \qquad\text{(3)}
```

This also disposes of $F=0$, since it would leave $\delta=0$.

Now $B'$ and $F'$ are coprime. Since $B'(x)\mid F'(x)$, the nonzero integer resultant is divisible by $B'(x)$ by the [single probe lemma](../../../../../Math/RationalExpressions/Consecutive/PolynomialProbes.lean). Write $c$ for the leading coefficient of $B'$. Each of its roots $\gamma$ satisfies $|x-\gamma|\ge x/2$. Consequently

```math
 (x/2)^\delta \le |B'(x)|
 \le |\mathrm{Res}(B',F')|
 \le (2^k t k^f)^\delta
 \left(|c|\prod_\gamma\max(1,|\gamma|/k)\right)^{\deg F'}
 \le (2^k t k^f)^\delta k^{ed}.
```

The middle bound uses the coefficient sum for $F'$ at radius $k$, multiplied by $\max(1,|\gamma|/k)^{\deg F'}$. Thus $\delta(z-f)\le de$. Combining this with (3) yields $(z-v-e)(z-f)\le de$, as required.

## Consequence for every edge

The fraction rules give $M_k(U),M_k(V)\le 2t(2k)^s$ using the weighted coefficient sum and the two formal input pairs $(1,0),(0,1)$ as in the [nested example](Nested.md). In independent variables every raw monomial has coefficient $\pm1$ and is squarefree. Each component has at most $2^k$ monomials. Consequently $M_k(A)\le 2^k(2k)^a$ and $M_k(B)\le 2^k(2k)^b$.

We may therefore take $f=a+s+O(k/\log k)$, $v=s+O(k/\log k)$, $e=\ell+O(k/\log k)$, and $d=a+s$. A late hit has $x>t(k-m)^m-m$ for $m=\lfloor(k-1)/2\rfloor$, so $z\ge k/2-o(k)$. Under (1), $z$ exceeds both $f$ and $v+e$ by a fixed fraction of $k$ for large $k$. The quadratic inequality would give

```math
 (k/2-s-a)(k/2-s)\le (k/2)\ell+o(k^2),
```

contradicting (1).

The test is necessary at **every** cut, in either orientation for which the tested component is nonzero. Its limitation is visible when both ordinary degrees plus $s$ already exceed half the width. Then (1) cannot apply, even when the final target equation has small degree.
