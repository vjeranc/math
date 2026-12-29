# How many extra factors can a cancellation buy?

Consider $y_0y_3-y_1y_2$. A common translation cancels the quadratic terms. Each original monomial contains two inputs, but the result moves with degree only one. We gained one factor using four inputs.

**This rate is sharp for the entire four-operation grammar**, provided we first collect certain literal differences. The statement concerns the degree with the offsets independent. Further cancellations on the consecutive offsets are measured separately below. This is a mathematical proof outside Lean.

## Statement

Give every leaf its own variable $y_i$, translate all leaves by $z$, and use the [raw fraction rules](Translation.md) to form $P,Q$. Let $p,q$ be their degrees in $z$ with independent offsets. At a positive integer target $t>2$ put $H=P-tQ$ and $g=\deg_z H$.

Regrouping additions and subtractions can exhibit disjoint differences of literals as fixed operands. A fixed operand still depends on its two original variables but is unchanged by translation. Suppose the regrouped expression has $u$ ordinary moving literals. For any raw polynomial $F$ let $\nu(F)$ count the **most** moving literals in any single monomial, before substituting $y_i+z$. Fixed operands count as zero.

**Theorem.** There is such a regrouping for which

```math
\nu(P)\le p+\lfloor u/4\rfloor,\qquad
\nu(Q)\le q+\lfloor u/4\rfloor,\qquad
\nu(H)\le g+\lfloor u/4\rfloor.
```

The first two inequalities do not require a target. The third uses $t>2$. For instance, $(y_1+y_2)/y_3$ at target 2 gives the invariant $y_1+y_2-2y_3$. One cannot pair all three literals. For sharpness multiply any number of disjoint copies of $y_0y_3-y_1y_2$. The generic degrees add, and no signed sum of bare literals is present. In contrast, $y_0+y_3-y_1-y_2$ needs to be regrouped into two differences to see its zero cost in moving literals.

## Proof by regrouping

First flatten each connected group of additions and subtractions into a signed sum. Wherever two bare literals occur with opposite signs in such a sum, make them a single difference and treat it as one fixed symbol. Repeat until no such pair remains. A sum with a contraction can start with one of its new differences, followed by the other terms with their signs.

This preserves the raw pair upon expanding the differences. The denominator of a signed sum is the product of the summands' denominators, and each signed numerator is multiplied by all other denominators. The two regrouped literals both had denominator one. No new division is introduced. Every subtree of the resulting tree has no remaining opposite bare literals in a signed sum.

A contracted difference is treated as an independent scalar symbol. This is legitimate because it is one coordinate in an invertible linear change of variables on two otherwise unused labels. A fixed symbol has shift degree zero and is still a variable in the coefficient field. Here **constant** means independent of all variables, including those symbols.

Write the leading behavior of a subtree as $z^\delta(c+O(1/z))$ with $\delta=p-q$. The [leading coefficient lemma](Degree.md) gives two facts. A cancellation at addition or subtraction requires equal orders and constant leading coefficients on both sides. When it happens the order drops by exactly one and the new leading coefficient is nonconstant. The proof still works with fixed symbols because the lemma's hypothesis of constant leading coefficient is false for a fixed leaf.

Define the integer

```math
R=u-4\max\{\nu(P)-p,\nu(Q)-q\}.
```

We prove $R ≥ 0$ by induction on this tree. When $c$ is constant maintain four additional properties.

1. $R ≥ 1$.
2. If $R=1$, the order is one. Expanding just the dominant additions and subtractions gives a single signed moving literal plus terms of strictly smaller order. In particular $|c|=1$.
3. If $R ≤ 2$, the possibilities for $(\delta,|c|)$ are $(1,1),(1,2),(2,1),(0,1)$. In the first case we have the same single signed literal description.
4. If $R ≤ 3$ and $\delta=0$, then $|c|\le2$.

A moving literal has $R=1$. A fixed symbol has $R=0$ and nonconstant $c$.

**Combining two branches.** At a product, quotient, or sum without leading cancellation,

```math
R\ge R_1+R_2.
```

Indeed, a product of two raw components adds their degrees and their moving counts. In a sum, before any leading cancellation, the new numerator degree is the larger of $p_1+q_2$ and $q_1+p_2$. Either set of monomials pays at most the sum of the two maximum excesses. The new denominator is $Q_1Q_2$. A leading cancellation can therefore only change the inequality to $R\ge R_1+R_2-4$.

First consider the operations without leading cancellation. If the result has constant $c$, a strictly dominant summand inherits that coefficient up to sign. This child has $R_i\le R$ and the other summand is lower order, so all four properties pass to the result. In every other case, both children have constant leading coefficients by independence. Thus $R ≥ 2$. If $R ≤ 2$, each child has $R_i=1$. A sum without cancellation gives order one and leading magnitude two, a product gives order two and magnitude one, and division gives order zero and magnitude one.

For property 4 in this last setting, one child has $R_i=1$ and the other has $R_j\le2$. Equal-order addition cannot give order zero. A product would need order $-1$ on the other side, which property 3 excludes. A quotient must compare two order-one terms, with magnitudes in $\lbrace 1,2\rbrace$. This proves property 4.

**When the leading terms cancel.** If $R_1+R_2\ge4$, the new $R$ is nonnegative, and the new leading coefficient is nonconstant. Otherwise one child has $R_i=1$ and the other $R_j\le2$. Both must have order one with equal leading magnitudes one. By properties 2 and 3, expanding the dominant signed sums exposes one bare literal on each side. Their signs must be opposite. This contradicts the initial regrouping and completes the induction.

**Attaching the target.** If $g=\max(p,q)$, the bound for $H$ follows immediately. Otherwise $p=q$, $c=t$ and $g=p-1$. Property 4 and $t>2$ force $R ≥ 4$. Hence both moving counts are at most $p-1+\lfloor u/4\rfloor$ as required.

## Consequence for any counterexample to the cutoff

In a window of width $k ≥ 4$, set

```math
m=\lfloor(k-1)/2\rfloor,\quad d=k-m,\quad Z=d^m,\quad W_r=(k-r)^r.
```

Let $t$ be a missing positive identity. Assume the specialized polynomial $H$ is nonzero and has a positive root $x>tZ-m$. Write $h$ for its degree **after** inserting the consecutive offsets, and $\ell=g-h$ for the degree lost at that step. Let the theorem expose $r$ pairs and leave $u$ moving literals. Then $2r+u\le k$ and $u ≥ 1$. The same argument applies to a nonzero raw numerator required to stay nonzero at a division. Use that numerator alone for $H$, keeping $t$ as the window's missing identity.

**Finite test.** Every such root must satisfy

```math
\boxed{Z<2^u W_r (k/2)^{\lfloor u/4\rfloor+\ell+1}.}
```

To see this, set $L=k/2$, $c_0=(k-1)/2$, and $Y=X+c_0$. Give a polynomial the coefficient norm $\lVert \sum_j a_jY^j\rVert_L=\sum_j |a_j|L^j$. A moving literal costs at most $L+c_0\le2L$.

First keep the variables independent. Sum the absolute monomial coefficients, weighted by 2 per moving literal and by $\max(2,|i-j|)$ per fixed difference. The numerator has weighted sum at most the product of all weights and the denominator at most half that product. This is the [fraction bound](../../../../../Math/RationalExpressions/Grammar.lean) with the triangle inequality and submultiplicativity of the weighted coefficient sum. The target costs a further factor $1+t/2\le t$. The [padded matching bound](../../../../../Math/RationalExpressions/Consecutive/Matching.lean) gives $W_r$ since a positive degree requires at least one moving literal.

Each monomial needs at most $g+\lfloor u/4\rfloor$ replacements of 2 by $2L$. Hence

```math
\|H\|_L\le t\,2^u W_r L^{g+\lfloor u/4\rfloor}.
```

The specialized leading coefficient is a nonzero integer even if $c_0$ is a half-integer. Since $y=x+c_0>tZ\ge L$ and $h ≥ 1$, the equation at the root implies $y^h\le(y/L)^{h-1}\lVert H\rVert_L$. Substitution gives the finite test.

**Large widths.** Put $s=m-r$. Each successive ratio $W_{j+1}/W_j$ for $j<m$ is at least $d/e$, since it equals $(k-j-1)(1+1/(k-j-1))^{-j}$ and $j\le k-j-1$. Therefore

```math
\ell>s-\lfloor u/4\rfloor-1-\frac{s+u\log 2}{\log d}.
```

Using $s\ge u/2-1$ and $d ≥ 3$, we get the simpler inequality

```math
\boxed{\ell>\frac u4-2-\frac{(1/2+\log 2)u}{\log d}.}
```

This has two implications.

* If the degree survives specialization ($\ell=0$), then for all sufficiently large $k$ a late root can leave **at most eight moving literals**. Indeed once $(1/2+\log 2)/\log d<1/36$, any $u ≥ 9$ is impossible. The previous inequality then forces $s ≤ 3$ for all sufficiently large $k$, so at least $m-3$ pairs must be present.
* Along a sequence of late roots with $k,u\to\infty$, the ratio $\ell/u$ must have lower limit at least $1/4$. Thus an unbounded number of moving literals requires substantial cancellation specific to the offsets.

The asymptotic threshold is large. Use the finite test at a stated width. For example, at $k=200$, with $r=40$ pairs and $u=120$ moving literals, it requires

```math
101^{99}<2^{120}160^{40}100^{31+\ell}.
```

The first passing exponent is $\ell=7$. **At least seven degrees must disappear** when these offsets are specialized. This is a necessary condition, and does not assert that a tree giving a late root exists. The [exact test](scripts/support.py) also implements the regrouping and computes the monomial counts.

This result does not settle the cases with extra cancellation, or even every arrangement of the remaining eight literals. The [affine theorem](Affine.md) and [two-input proof](TwoInputs.md) use additional structure.
