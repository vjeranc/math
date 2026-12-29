# Nine consecutive inputs · A143193

**Input** · 3,002 through 3,010

**Output** · 134, the smallest nonnegative integer you cannot make.

Use any subset of the nine inputs, each at most once, with $+,-,\times,/$ and parentheses. For example, these inputs give 133.

```math
((3008-3002)(3007-3004)+(3006-3005))(3010-3003)
=(6\cdot3+1)\cdot7=133.
```

Gilles A. Fleury asked two questions in [A143193](https://oeis.org/A143193). The eventual answer is **134** and the first start giving that answer is **3,002**. The first start from which the answer stays 134 is **83,747**.

## Why are those starts so far apart?

For every start before 3,002 there is some way to make 134. At 3,001, for example,

```math
\frac{3009/(3004-3001)-3005/(3007-3002)}{3006-3003}
=\frac{1003-601}{3}=134.
```

At much larger starts, other expressions work. At 83,746 the middle input is 83,750. Pair the four smallest inputs with the four largest in order. Each difference is 5, so dividing the middle input by their product gives $83750/5^4=134$. This is the last possible start for making 134. The cutoff formula gives $1+134\cdot5^4-4=83747$.

## What was checked?

- [Lean](Proof.lean) proves that 0 through 133 are always attainable and verifies the construction at 83,746. In particular 103 is covered, contradicting the value listed at index 8 of [A071905](https://oeis.org/A071905). The [explicit expression](../Stabilization/README.md) works for all starts.
- The [first-occurrence check](../Stabilization/scripts/first/README.md) makes 134 at every earlier start and rules it out at 3,002.
- The [polynomial check](../Stabilization/scripts/README.md) excludes 134 for every start from 83,747 onward. Both exclusions permit fractions.

## How OEIS numbers the rows

The [published table](https://oeis.org/A143193/b143193.txt) begins with 7,187 at row 1. Yet $9\cdot8\cdot5\cdot4(3+2)-(6+7)=7187$ uses only numbers from 1 through 9. All 51 rows agree with integer division when the smallest input is the row number minus one. Under that numbering the first 134 would be row **3,003**, and the constant part would start at row **83,748**. The numbers above follow the mathematical definition and use the smallest input.

[Statement](Statement.lean) · [All six problems](../README.md) · [General theorem](../Stabilization/README.md)
