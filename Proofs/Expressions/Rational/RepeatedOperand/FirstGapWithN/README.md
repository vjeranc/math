# What is the first positive integer missing with n copies of n?

With **two copies of 2** the only values are $0,1,4$. Division gives $2/2=1$,
while addition and multiplication both give 4. The first missing positive
integer is **2**.

[OEIS A182002](https://oeis.org/A182002), submitted by Ali Dasdan in 2012,
asks for this first gap using exactly $n$ copies of $n$. Use $+,-,\times,/$
and parentheses, allowing fractions and negative values along the way.
Division by zero is excluded.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Shared recurrence](../README.md)

## Formula and proof

The roots of $P_{n,n}$ are exactly the attainable values. The first gap is
the first positive integer at which this polynomial is nonzero. Write
$\Delta f(x)=f(x+1)-f(x)$ and $\Delta^0 f=f$. The
[shared first-gap theorem](../../../../../Math/RationalExpressions/FirstGap.lean)
gives

```math
a(n)=G(n,n)=1+\min\{j\ge0 : (\Delta^j P_{n,n})(1)\ne0\}.
```

For two 2s, $P_{2,2}(1)=0$ and $\Delta P_{2,2}(1)=P_{2,2}(2)\ne0$.
This gives $1+1=2$. For every positive $n$ the Lean proof establishes
both that $a(n)$ is missing and that all smaller positive integers occur.

This is an exact recurrence. No general closed form is supplied. The
[table for the counting problem](../CountIntegers/README.md#computed-values)
also reports the gaps computed for $n=16,17,18$.
