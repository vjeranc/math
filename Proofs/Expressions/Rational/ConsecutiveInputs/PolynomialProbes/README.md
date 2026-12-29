# Testing a possible hit at many points

**A test for every expression tree, including nested divisions.** A legal hit at a start $x$ forces a product of integers to divide another integer computed without knowing $x$. If the second integer is nonzero and smaller than the product at every late start, this rules out the tree in one step.

[Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [The cutoff problem](../README.md)

## A small example

If $H(X)=X-61$ vanishes at $x$, then $x+j$ divides $H(-j)$ for each offset $j$. For $j=0,1,2$ the three magnitudes are 61, 62 and 63. We can combine the tests even when some divisors share primes. In general, if each $x+j$ divides the same positive integer $M$ and the offsets are distinct in $[0,k)$, then

$$
\prod_j(x+j)\mid M(k-1)! .
$$

For example $6,7,8$ all divide $168$. Their product $336$ divides $168\cdot2!$ exactly. The point of this version is that the shared factor $M$ is charged only once.

## What replaces a point when a denominator has no integer roots?

Clear all fractions without canceling, giving $P/Q$. At a defined hit of $t$, the integer polynomial $H=P-tQ$ vanishes at $x$. This direction preserves the division guards. A root by itself need not be a defined hit.

Use any nonempty finite list of nonconstant integer polynomials $G_i$ with $G_i(x)\ne0$. Write $R(G,F)=|\operatorname{Res}(G,F)|$. This resultant is the magnitude of an integer obtained by eliminating $X$. For monic $G$ it is the magnitude of the product of $F$ over the complex roots of $G$, with multiplicities. In particular $G=X+j$ gives $|F(-j)|$.

Suppose $H\equiv V_i W_i\bmod G_i$ for each $i$. Choose common multiples

$$
 M=\operatorname{lcm}_i R(G_i,V_i),\qquad
 L=\operatorname{lcm}_i\prod_{j\ne i}R(G_i,G_j)
$$

or any multiples of them. Then Lean proves

$$
 \boxed{\quad\prod_i|G_i(x)|\mid M L\prod_i R(G_i,W_i).\quad}
$$

The choice $V_i=H,\ W_i=1$ always works. A better factorization may separate a large common contribution from small individual ones.

**Why it works.** The resultant of $G$ and $F$ is an integer polynomial combination of them. Thus $|G_i(x)|$ divides $R(G_i,V_i)R(G_i,W_i)$, and each pairwise gcd divides its pairwise resultant. For each prime choose an index where it divides $|G_i(x)|$ to the highest power. The contribution at that index fits in $M\prod_i R(G_i,W_i)$. All the others fit in the product of gcds for that one index, hence in $L$. For $G_i=X+i$ the full overlap row is $i!(k-1-i)!$, a divisor of $(k-1)!$.

## How far does this get us?

The following applications are mathematical proofs outside Lean.

- [A quadratic bound at any cut](AnySubtree.md) relates the number of outside labels, the degree of one component and the loss of degree in the other. It permits arbitrary nesting on both sides.
- [An explicit nested family](Nested.md) allows an arbitrary surrounding tree. Starting at width 25 a sum of the indicated cubic fractions cannot occur anywhere in a late hit if it occupies at least five sixths of the labels.
- [Translated denominator factors](TranslatedFactors.md) gives the exact cutoff for a broader rule at sufficiently large widths. It permits sums of nested terms with enough distinct factors of fixed shapes, even when both raw components reuse many of the same labels.
- [Arbitrary polynomial denominators](../MatchedInputs/AlgebraicPoles.md) gives the exact cutoff for all sufficiently large widths for signed sums of disjoint polynomial quotients. It also gives a sufficient degree condition for nested terms.
- [Constant numerators inside a tree](../MatchedInputs/NestedBlocks.md) applies the linear tests to copies of the [twelve-input obstruction](../DegreeObstruction/README.md).

The universal divisibility statement does not ensure a useful choice of probes. A shared root may make a resultant zero. Even with nonzero resultants, the bound may be too large. No argument here proves that every possible late hit has enough probes with a small enough bound.

The size issue already appears for a linear equation. The actual last witness has $H=X+m-tD$ with $D=(k-m)^m$. Change the constant by just one unit to get $H_*=X+m-tD-1$. This polynomial has a root at the proposed cutoff itself, and every probe passes there since $|\operatorname{Res}(G,H_*)|=|G(tD-m+1)|$. This is an example of a polynomial, with no claim that an allowed tree produces it. It illustrates exactly why a proof needs the restrictions on how the labels are used.

## Library

[Integer target polynomials](../../../../../Math/RationalExpressions/Consecutive/TargetPolynomial.lean) · [Linear probes and gcds](../../../../../Math/RationalExpressions/Consecutive/ProbeDivisibility.lean) · [Resultants and products](../../../../../Math/RationalExpressions/Consecutive/PolynomialProbes.lean)
