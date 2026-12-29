# Why the first gap eventually stops changing

Pick a fixed number $k$ of consecutive integers. Start at $x$ and combine any subset with $+,-,\times,/$, using each input at most once. Intermediate fractions are allowed. The answer is the least nonnegative integer you cannot make.

**For every fixed width, the answer eventually becomes constant.** Lean proves this even if we do not know what that constant is. For example, with five inputs the constant is 7, and from 62 onward every start gives 7.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Examples for six widths](../README.md)

## Why the answer settles down

With five inputs, $(x+4)-(x+1)$ always makes 3. In contrast, $(x+2)/9$ makes 7 only at $x=61$. Here the 9 comes from $((x+3)-x)((x+4)-(x+1))$.

Every expression falls into one of these two categories for a specified target $t$. Write its value as a fraction of polynomials $P(x)/Q(x)$. The equation is $P(x)-tQ(x)=0$. Either this polynomial vanishes identically or it has only finitely many roots. The denominator keeps track of every illegal division. If it is identically zero the expression never works. Otherwise it rules out only finitely many starts.

For fixed $k$ there are finitely many ways to build expressions. Only finitely many numbers can be constant outputs. Take $T_k$ to be the smallest nonnegative integer that no expression produces identically. Once the finitely many exceptions for targets through $T_k$ are past, every smaller target can be made and $T_k$ cannot.

The [Lean argument](../../../../../Math/RationalExpressions/Consecutive/Stabilization.lean) proves this for rational intermediates. From width four onward zero is always available, so $T_k$ is the quantity defined by [A071905](https://oeis.org/A071905) at index $k-1$.

## How late can we still make the eventual gap?

Suppose we want a large denominator without using an input twice. With $r$ disjoint pairs, subtract the $r$ smallest inputs from the $r$ largest. This maximizes the sum of the differences. Their product is greatest when every difference is equal. The [exact maximum](../../../../../Math/RationalExpressions/Consecutive/DisjointDifferences.lean) is $(k-r)^r$.

Leave one input for the numerator. Put $m=\lfloor(k-1)/2\rfloor$ and $d=k-m$. Pair offset $i$ with $i+d$ for $0\le i<m$. All $m$ differences equal $d$, and $x+m$ is unused. We can therefore make

```math
\frac{x+m}{d^m}=T_k \qquad \text{at } x=T_k d^m-m.
```

This proves the [lower bound](../../../../../Math/RationalExpressions/Consecutive/Cutoff.lean) for the permanent cutoff $C_k$ at every width $k ≥ 4$,

```math
C_k \ge 1+T_k d^m-m.
```

With five inputs and $T_5=7$ this bound is $1+7\cdot3^2-2=62$.

## What remains to get equality?

The [identity recovery theorem](../IdentityRecovery/README.md) proves that all smaller targets can be made from the proposed cutoff onward, including at holes of a particular formula. For every $k ≥ 4$ equality is now equivalent to just one exclusion, that $T_k$ can never be made after $T_k d^m-m$.

[One varying input](../MatchedInputs/README.md) proves in Lean that the displayed construction is optimal among all trees with one remaining input and matched constant blocks. A [separate bound](RootBounds.md) rules out any late root of a raw target polynomial of degree at least $\lfloor k/2\rfloor$ when $k ≥ 13$. It also applies to the polynomials recording forbidden divisions in identities for smaller targets.

For the six widths in the [table](../README.md), we settle the full problem in two steps.

1. Lean checks the [list of expressions](../Coverage.lean) producing every smaller target for every start. For nine inputs, for instance, the list includes $(x_4-x_0)(x_6-x_1)(x_8-x_3)+(x_5-x_2)=103$, where $x_i=x+i$. This gives $4\cdot5\cdot5+3=103$ with no input repeated.
2. An [independent polynomial check](scripts/README.md) rules out the proposed target from the stated cutoff onward, over every allowed expression tree. This step is outside Lean.

Thus the bound is sharp in all six cases. The question of equality for arbitrary widths remains open. Determining the [first occurrence](scripts/first/README.md) is a different calculation.

Run the shared Lean theorem from the repository root with `lake build Proofs.Expressions.Rational.ConsecutiveInputs.Stabilization.Proof`.
