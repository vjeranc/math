# Checking the permanent cutoffs

With five inputs, can any expression produce 7 when the start is 62 or larger?
This checker rules out **every** such expression in one finite calculation. It
runs the same test for [all six problems](../../README.md). It uses exact
integer coefficients and runs independently of Lean.

From this directory, run the following with a C++17 compiler and OpenMP.

~~~sh
g++ -std=c++17 -O3 -fopenmp tail.cpp -o /tmp/consecutive-tail
OMP_NUM_THREADS=4 /tmp/consecutive-tail
~~~

Each width prints a line beginning with `pass` once all its exclusions are verified.
For example, `x > 61` means the target 7 is excluded for every integer start from 62
onward. See the [earlier-start check](first/README.md) to verify when 7 first goes missing.

## Why half a tree suffices

Take magnitudes and prune any zero child of an operation with nonzero output, keeping the other child. This is possible because subsets are allowed. Attach the target as another leaf at the root. At each internal vertex one incident magnitude equals the sum or product of the other two. Thus from either side the same five possibilities suffice, namely $a+b,|a-b|,ab,a/b,b/a$.

For a tree with $L$ leaves including the target, either an edge bisects the leaves or an internal vertex separates three groups each smaller than $L/2$. Indeed, orient every unequal split toward the larger side. In the absence of an equal split a sink has the stated property. Thus branches of at most five leaves suffice here.

## Comparing all expressions at once

Here $k$ is the number of inputs and $t$ is the proposed first gap. Put $m=\lfloor(k-1)/2\rfloor$ and $d=k-m$. The [last construction](../README.md) uses the start $td^m-m$.

For each subset, [the checker](tail.cpp) generates those branch functions by all binary splits. With $Y=x+\lfloor k/2\rfloor$ and $R=td^m-m+\lfloor k/2\rfloor$, the desired domain is $Y>R$. Order the functions at infinity using the leading coefficient after clearing denominators. Partition each list into chains of functions whose order is certified throughout the domain. For a bisecting edge compare one side with its two neighbors in each opposing chain. For a three-way split combine the two smaller branches and compare the results with the third. Transitivity makes adjacent comparisons sufficient.

The sign test is Horner evaluation at $R$. For a polynomial with positive leading coefficient, nonnegative partial evaluations imply strict positivity for $Y>R$. This follows by induction from the leading term. The test verifies both the signs of oriented differences and strict separation in each lookup.

## Integer size bounds

For the six widths the sum of the absolute coefficients of both components of any raw fraction is bounded by the product of the leaf norms. Each operation uses a subset of the four possible products. Each input costs $2+|i-\lfloor k/2\rfloor|$ and the target costs $t+1$. The product on disjoint labels is at most $135\cdot6^2\cdot5^2\cdot4^2\cdot3^2\cdot2$, which fits in signed 32 bits. Cross products within a chain may reuse labels, but each branch has norm at most $135\cdot6^2\cdot5^2=121500$. Its square is below the program's bound of $15\cdot10^9$. The Horner loop can stop once the next multiplication would exceed that bound, since $R\ge2$ and every remaining coefficient is smaller in magnitude. All comparisons use signed 64-bit arithmetic.
