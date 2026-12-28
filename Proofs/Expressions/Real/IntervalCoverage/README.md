# How far do a given number of fours reach?

For each integer $t\ge0$, every integer $x$ with $|x|\le R$ can be written with the displayed number of fours. In particular, **four fours suffice through 877** and **five suffice through 1,597**. These bounds give constructions. The minimum for an individual target can be smaller.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Real grammar](../../../../Math/Shared/RealFours.lean)

Ball’s [September 1912 addenda](https://archive.org/details/mathematicalrecr00ball_0/page/n21/mode/1up) report four-four coverage through 877. The [seven gaps](../../../../Math/ThreeFours/History.md) in his list through 1,000 are the seven targets from 878 through 947 listed below. The Lean proof starts at 877 and extends coverage by adding fours.

| Number of fours | Inclusive radius $R$ | Theorem in `ThreeFours.Tape` |
|---|---|---|
| $4+4t$ | $871\cdot265^t+6$ | `coverage_base_265` |
| $5$ | $1597$ | `start5` |
| $9+6t$ | $114493\cdot133496^t+307128$ | `coverage_base_133496` |
| $363+6t$ | $2^{1021}\cdot362880^t+2^{1007}$ | `coverage_base_362880` |

## From residues to intervals

Choose one representative $z$ of each residue modulo $b$, all with $|z|\le B$ and each costing $k$ fours. If $|x|+B\le bs$, choosing the residue of $x$ gives $x=bq+z$ with $|q|\le s$. Starting from coverage through $s$, the cost of the new interval adds $k$ and the cost of $b$. [`Complete.lift` and `tower`](../../../../Math/FourCountBounds/Cover.lean) prove the step and its iteration.

Each base costs [one four](../../../../Math/FourCountBounds/BatchUpper.lean). Writing $D$ for derangements, $D(4)=9$ and $(\sqrt{D(4)})! = 6$ give access to $D(6)=265$, $D(9)=133496$ and $9! = 362880$. The representatives cost three fours for base 265 and five fours for each larger base. This explains the increments of four and six in the table.

[Data](Data.lean) certifies the initial interval and residue representatives for bases 265 and 133496. [WideData](WideData.lean) supplies the additional representatives for base 362880. The [expression checker](../../../../Math/FourCountBounds/Circuit.lean) charges for both operands even when their proofs are shared. Extra fours can be spent multiplying by $D(\sqrt{4})=1$.

## Individual witnesses

[Examples](../../../../Math/FourCountBounds/Examples.lean) gives expressions using four fours for 101, 113, 1,597 and 1,598. Five fours suffice for 878, 881, 893, 917, 943, 946, 947 and 421,621. The exact minima of 101, 113 and the seven targets from 878 through 947 remain unsettled here. The minimum for [91](../MinimumFor91/README.md) is four.

Run `lake build Proofs.Expressions.Real.IntervalCoverage.Proof` to check `Proofs.Expressions.Real.IntervalCoverage.proof`.
