# How many integers can n copies of n make?

With **three copies of 3** the distinct nonnegative answers are
$0,2,3,4,6,9,12,18,27$. The count is **9**. For example, $3-3/3=2$,
and $3(3+3)=18$.

[OEIS A258097](https://oeis.org/A258097), submitted by Alois P. Heinz in 2015,
counts each nonnegative integer once, however many expressions produce it.
Use exactly $n$ copies of $n$ with $+,-,\times,/$ and parentheses. Intermediate
results may be negative or fractional. Division by zero is excluded.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Shared recurrence](../README.md)

## Formula and proof

Let $P_{b,k}$ be the [spectrum polynomial](../../../../../Math/RationalExpressions/Spectrum.lean)
for $k$ copies of $b$. For $n\ge1$,

```math
a(n)=\deg\gcd\left(P_{n,n}(T),\prod_{j=0}^{n^n}(T-j)\right).
```

The [height bound](../../../../../Math/RationalExpressions/Grammar.lean) puts
all nonnegative integer results in $[0,n^n]$ for $n\ge2$. For $n=1$ the
single input yields 1. Each integer in the interval occurs exactly once as a
root of the product. The gcd has the attainable integers as its roots,
each with multiplicity one, so its degree counts them. The
[general counting lemma](../../../../../Math/RationalExpressions/Counting.lean)
proves this for any finite set of rational targets.

Together with the shared recurrence this gives an exact answer at each
positive index. No general closed form is supplied.

## Computed values

Lean verifies the recurrence for all positive indices. The values below come
from separate C++ computations. At $n=18$, the versions with and without
regrouping gave matching SHA-256 digests of the full sorted list of nonnegative
integers.

| $n$ | Distinct nonnegative integers | [First missing positive integer](../FirstGapWithN/README.md) |
|---:|---:|---:|
| 16 | 21,282,505 | 41,671 |
| 17 | 65,716,982 | 113,989 |
| 18 | 278,098,585 | 266,522 |
