# What is the first positive integer missing with n copies of 9?

With **three copies of 9** the first missing positive integer is **1**.
The first operation on two 9s produces one of $0,1,18,81$. Combining any
of these with the remaining 9 in either order cannot give 1. With only two
9s, $9/9=1$ and the first gap is 2. The exact number of copies matters.

[OEIS A066409](https://oeis.org/A066409), submitted by Joe K. Crump in 2001,
keeps the input value fixed at 9 and varies the number $n$ of copies.
Use exactly $n$ copies with $+,-,\times,/$ and parentheses. Intermediate
values may be negative or fractional. Division by zero is excluded.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Shared recurrence](../README.md)

## Formula and proof

Let $P_{9,n}$ have the attainable values as its roots. The
[shared first-gap theorem](../../../../../Math/RationalExpressions/FirstGap.lean)
applies with $b=9$ and $k=n$. For $\Delta f(x)=f(x+1)-f(x)$ and $\Delta^0 f=f$,

```math
a(n)=G(9,n)=1+\min\{j\ge0 : (\Delta^j P_{9,n})(1)\ne0\}.
```

With three 9s, $P_{9,3}(1)\ne0$, so the minimum order is already zero.
In general, each consecutive root starting at 1 delays the first nonzero
difference by one order. The Lean proof establishes that the answer is
missing and that every smaller positive integer can be made.

This is an exact recurrence for every positive $n$. No general closed form
is supplied.
