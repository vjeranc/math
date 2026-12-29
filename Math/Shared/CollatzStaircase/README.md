# How Lean builds the Collatz staircase table

Each bit represents a whole class of inputs. We can check small inputs directly. For larger inputs the question is **can we choose a move that reduces the offset and stays in the table for every possible outcome?**

The [relaxed Collatz](../../../Proofs/Collatz/RelaxedToOne/README.md) and [inverse](../../../Proofs/Collatz/OddGeneration/README.md) proofs use the same table. The construction lives in [Construction.lean](Construction.lean). The [proof](../CollatzStaircase.lean) explains why its finite checks suffice.

## What one bit means

The rectangle has $i$ rows and $j$ columns. A staircase is a set of squares closed under moving left or down. Square $(r,s)$ has weight $2^r3^s$, with the column and row numbered from zero. Write $a=3^i$, $b=2^{j+1}$ and $X$ for one less than twice the total weight. A retained state guarantees `Stair.E a b (X+1)` for every matching input with $X ≥ 20$. A discarded state gives no conclusion. The link to paths is `Stair.E.path`. Given integer endpoints $A,B$ with $X=a(2A-1)-bB$, the staircase gives a path from $A$ to $B$ using exact halving and the step $n\mapsto 3n-1$. Negating both endpoints switches the sign of the constant.

- The cell records the two ratios $X/a$ in $[1,9)$ and $X/b$ in $[1,16)$. Each multiplication by 3 on the first axis or by 2 on the second advances 26 bins. That gives $52 × 104$ cells.
- Within a cell, the residues of $X/a\pmod{32}$ and $X/b\pmod{81}$ use modular inverses. There are 16 and 54 possible unit residues, giving 864 bits per cell. Bit $54u+v$ selects the pair `(uv u, vv v)`.
- Index 182 represents ratio 1 on each axis. The preceding $7 × 26$ indices give room for a step that dips below 1. Adding 26 and updating the residue moves it back up one scale.

[Geometry.lean](Geometry.lean) generates the endpoints by rounding $10^{10}p^{k/26}$ for $0\le k<26$ using integer comparisons. It extends them by the exact rule $g_p(r+26)=p\thinspace g_p(r)$. It also constructs the residue order and the bit shifts for each transition.

## From 4,672,512 candidates to 3,605,916 states

1. **Check the base range.** Start with every bit set. For $20\le X\le2350$, `initial` tests the relevant powers of 3 and 2. If `search` finds no staircase, clear the corresponding bit. This eliminates 2,322 states.
2. **Try the moves.** Above 2350, choose the first or second axis and a number of preparatory shifts. There are four choices of shift count on the first axis and six on the second. Put the chosen axis first, swapping $a$ and $b$ if needed. Write $u=X/a$, $v=X/b$ and let $q$ be the prime on the second axis. Removing a strip gives $Y=(X-a)/q$ and transforms the two ratios by

```math
(u,v)\longmapsto\left(\frac{u-1}{q},\;v\frac{u-1}{u}\right).
```

3. **Keep a move only if every possible successor survives.** The image can cross cell boundaries. Division can have two or three residue lifts. [Transitions.lean](Transitions.lean) intersects the masks across cells and lifts, then takes the union over moves.
4. **Repeat until nothing changes.** `nextTable` reads one snapshot and processes independent rows in parallel. There are 56 rounds with deletions. Round 57 leaves the table unchanged.

In set notation, let $S_0$ be the states that pass the base test. Write $T(s,m)$ for all possible successors of a legal move $m$ at state $s$. Each pass computes

```math
S_{k+1}=\{s\in S_k : \exists m\text{ legal at }s,\ T(s,m)\subseteq S_k\}.
```

Every changing pass deletes at least one bit. Any closed subset of $S_0$ survives each pass by induction, so the stabilized set is the largest such subset **for these cells and moves**. The reachability proof needs only closure, the base cases and one starting bit.

## Two entries by hand

**A deletion.** Take $i=1$, $j=0$ and $X=23$. With no columns the only possible weight is zero, so the search for $X+1=24$ fails. The ratios $23/3$ and $23/2$ land in cell $(230,273)$. The residues are 29 and 52, at indices 5 and 10. The base test therefore clears bit $54\cdot5+10=280$.

**The starting bit.** In cell $(182,182)$, bit 0 means residues $(1,1)$. One successful move shifts the first axis once to index 208. The first residue becomes 3. The possible successors occupy rows 182–183 and columns 166–168. The congruence $2z+1\equiv3\pmod{32}$ gives the two lifts 1 and 17. Normalizing the second axis adds 26 to each column and multiplies its residue by 2. The six resulting cells must all retain bits 1 and 433.

```lean
import Math.Shared.CollatzStaircase.Table
open Stair

#eval search 1 0 24 1                              -- false
#eval (masks 230 273).testBit 280                   -- false
#eval (masks 182 182).testBit 0                     -- true
#eval [182, 183].all fun r => [192, 193, 194].all fun s =>
  (masks r s).testBit 1 && (masks r s).testBit 433 -- true
```

## Calculation and proof

[Table.lean](Table.lean) uses `eval%` once to store 52 row values in the compiled module. Lake reuses them until its inputs change. The original C++ search pruned in place, checked the base range and pruned again. A Python script reordered the residues and compressed the masks. Lean checks the base range first and prunes in parallel. Both versions produce the same 4,672,512 bits in Lean’s residue order.

[Checks.lean](Checks.lean) uses `decide +kernel` to prove `cases_ok` for the base range, `closed` for every row and `init` for the starting bit. The [soundness proof](../CollatzStaircase.lean) checks the interval bounds and residue transformations and proves the descent by strong induction on $X$. The kernel never needs to replay 57 rounds or assume the generator is correct. `Stair.walk_of_same_sign` supplies these three checks to `Stair.join` for both the positive and negative paths.

After the [repository setup](../../../README.md#checking-the-proofs), inspect the cached table or replay each round with the [inspection script](../../../scripts/CollatzTable.lean).

```sh
lake build Math.Shared.CollatzStaircase
lake env lean --run scripts/CollatzTable.lean
lake env lean --run scripts/CollatzTable.lean --trace
```

The last command counts the deletions and compares the rebuilt table with every cached cell.
