# Arithmetic with a repeated number

Use exactly $k$ copies of the same number $b$. Combine them with addition,
subtraction, multiplication, division and parentheses. Fractions and negative
values may occur along the way. Division by zero is excluded.

| Problem | Inputs | Exact output for one example |
|---|---|---|
| [Count distinct nonnegative integers](CountIntegers/README.md) · [A258097](https://oeis.org/A258097) | $n$ copies of $n$ | Three 3s make 9 distinct nonnegative integers. |
| [First missing positive integer with n](FirstGapWithN/README.md) · [A182002](https://oeis.org/A182002) | $n$ copies of $n$ | Two 2s make 1 and miss 2. |
| [First missing positive integer with 9](FirstGapWithNine/README.md) · [A066409](https://oeis.org/A066409) | $n$ copies of 9 | Three 9s miss 1. |

All three proofs give **exact recurrences** for every positive $n$. No general
closed form is supplied. The count includes zero when it can be made. Both gap
questions begin at 1.

## One polynomial for all three problems

The [spectrum polynomial](../../../../Math/RationalExpressions/Spectrum.lean)
$P_{b,k}$ has a root at each attainable rational value and nowhere else.
For example, with two copies of $b>0$ the possible values are $0,1,2b,b^2$.
A repeated value contributes only once. The count and gap questions read
different information from the same polynomial.

## Proof of the recurrence

Start with $P_{b,0}=1$ and $P_{b,1}=T-b$. For $k\ge2$, split the copies into two groups of sizes $i$ and $k-i$. For the corresponding polynomials $P,Q$ write

```math
E(P,Q,F)=\operatorname{Res}_u\big(P(u),\operatorname{Res}_v(Q(v),F(T,u,v))\big).
```

Remove the factor of $Q$ at zero with its full multiplicity to form $Q_*=Q/T^{\operatorname{ord}_0 Q}$. Define

```math
\begin{aligned}
J(P,Q)={}&E(P,Q,T-u-v) E(P,Q,T-u+v)\\
         &\cdot E(P,Q,T-uv) E(P,Q_*,vT-u),\\
P_{b,k}={}&\operatorname{rad}\left(\prod_{i=1}^{k-1}J(P_{b,i},P_{b,k-i})\right)
\qquad(k\ge2).
\end{aligned}
```

Here the polynomial radical keeps one copy of each distinct monic irreducible factor. These equations use polynomial arithmetic without listing the expression trees. The intermediate degrees can still be large.

1. **Eliminate the inputs.** If the inputs split into linear factors, the resultant product formula gives a nonzero constant times the product of $F(T,x,y)$ over their roots $x,y$, with multiplicity. For the first three operations each factor is linear in $T$. For division, removing zero from the denominator roots makes $yT-x$ linear too. This also handles a right operand with no legal denominator, whose contribution is a nonzero constant.
2. **Combine all splits.** Every expression with at least two leaves has a final operation and an ordered split of its leaves. Conversely each pair of input expressions realizes the corresponding legal output. The product takes their union. Replacing it by its radical preserves exactly the rational roots, so induction gives the desired interpretation of $P_{b,k}$.
3. **Bound the integers.** For $b\ge2$ write each value as $a/d$ with integer numerator and nonzero integer denominator. At cost $k$ we can maintain $|a|\le b^k$ and $|d|\le b^{k-1}$. In a sum or difference, both cross products are at most $b^{k-1}$ in magnitude, and $2b^{k-1}\le b^k$. Products and quotients satisfy the same bounds directly. Thus every integer has magnitude at most $b^k$.

The [rational expression library](../../../../Math/RationalExpressions/README.md)
contains the grammar, the bound and the polynomial recurrence. The
[counting proof](CountIntegers/README.md) selects the nonnegative integer roots.

## First missing positive integer

Write $G(b,k)$ for the first positive integer missing with exactly $k$ copies
of $b$. The [shared first-gap theorem](../../../../Math/RationalExpressions/FirstGap.lean)
uses $\Delta f(x)=f(x+1)-f(x)$, with $\Delta^0 f=f$.

```math
G(b,k)=1+\min\{j\ge 0 : (\Delta^j P_{b,k})(1)\ne 0\}.
```

## Why the first nonzero difference detects a gap

Every attainable positive integer is [at most](../../../../Math/RationalExpressions/Grammar.lean)
$\max(2,b)^k$, so a first gap exists.
If $f$ vanishes at $x,\ldots,x+j-1$, then $\Delta^j f(x)=f(x+j)$.
For $j=0$ this is immediate. For the next order, subtract the order-$j$
differences at $x+1$ and $x$. The induction hypothesis gives $f(x+j+1)-f(x+j)$,
whose second term vanishes. Taking $x=1$ shows that the first nonzero
difference occurs exactly one position before the first missing positive integer.

Equivalently, the entire prefix through $r$ is covered precisely when

```math
\prod_{i=1}^{r}(T-i)\mid P_{b,k}(T).
```

Each linear factor tests one integer, and the factors are pairwise coprime.

## Computation

A linear factor $qT-p$ can be stored as its reduced rational root $p/q$. For nonnegative targets the [magnitude theorem](../../../../Math/RationalExpressions/Magnitude.lean) removes the need to keep both signs. The [context lemmas](../../../../Math/RationalExpressions/Context.lean) push the integer restriction back through one or two holes in an expression.

Run `lake build Proofs.Expressions.Rational.RepeatedOperand` to check the three proofs.
