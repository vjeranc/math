# Rational Dyck paths for relaxed Collatz

**Every positive integer can reach every positive target coprime to 3 along a strict rational Dyck path.** Both step counts can exceed any prescribed bound, and they can be chosen coprime. This strengthens the [relaxed reachability theorem](../RelaxedToOne/README.md).

Draw $U(x)=3x+1$ as a north step and $D(x)=x/2$ as an east step. An east step requires an even input. Let $a,b$ count all the $U,D$ steps and $u,h$ count those in a prefix. A [rational Dyck path](https://dmtcs.episciences.org/articles/2355/download#page=5) stays above the line from $(0,0)$ to $(b,a)$. Here we get the strict inequality

```math
bu > ah
```

at every nonempty proper prefix. The counts depend on the endpoints. The theorem does not prescribe a slope or a path length.

## What is minimal?

[Rotation.lean](Rotation.lean) and `reach_minimal` in [Proof.lean](Proof.lean) show that the starting position can be chosen to **strictly minimize both the number of cells and their weighted sum among cyclic rotations**. Compare the rotations as formal words. A rotation may fail exact halving from the original start, or it may change the endpoint. [Length](Length.md) is a separate optimization problem.

Write $w=ps$ and move $p$ to the end. Let $I$ count pairs consisting of a $D$ followed somewhere later by a $U$. These are exactly the cells of the Young diagram. The pairs within each part do not change, so

```math
I(sp)-I(ps)=(b-h)u-h(a-u)=bu-ah.
```

In particular, strict Dyck is equivalent to strict minimality of the cell count at the given starting position. This is the cyclic-shift principle behind the [rational Catalan count](https://dmtcs.episciences.org/articles/2355/download#page=5).

For weighted minimality, use the rectangle bound below also on the rotated word. Set $v=a-u$, $d=b-h$ and let $z'$ be its doubled weight. Strict Dyck gives $d,u>0$, so $3z'\ge 2^d3^u$. If $h,v>0$, the small-weight hypothesis gives $2^h<3^u$, hence $3z' > 2^b > 3z$. If $h=0$ then $d=b$, and if $v=0$ then $u=a$. In either case the same lower bound exceeds $3z$.

The weight claim needs more than strictness alone. For example $UDU^2D^9UD^4$ takes 189 to 1 and is strict Dyck. Moving its first 13 letters to the end increases the cell count from 12 to 14 and reduces the weight from 1,035 to 259.

In a related but distinct problem, [Halbeisen and Hungerbühler (1997), lemmas 4–5](https://www.math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf#page=5), optimize the least affine numerator over rotations of accelerated Collatz parity words at fixed counts. [Fernández and Ibáñez (2026), theorem 7.3](https://arxiv.org/pdf/2607.24844#page=12), express the optimizer as a Christoffel word. Here the endpoints are prescribed, the two move counts are free, and the legal moves are those of relaxed Collatz.

## Example from 27 to 1

The word $UD\thinspace U^3D^5\thinspace UD\thinspace UD^5\thinspace UD^4$ has $a=7$ and $b=16$. Its one triple step at an even input sends $124$ to $373$. In particular, this is a relaxed path. Termination of ordinary Collatz remains open.

![A strict path above the diagonal. After ten moves the value is 35. The six previous halvings and three remaining triple steps force the shaded rectangle.](path-27.svg)

The path visits these values in order.

```
27 → 82 → 41 → 124 → 373 → 1120 → 560 → 280 → 140 → 70 → 35 → 106
   → 53 → 160 → 80 → 40 → 20 → 10 → 5 → 16 → 8 → 4 → 2 → 1
```

At 35 the prefix has $u=4$ and $h=6$, giving $16u-7h=22$. The minimum over all interior vertices is 7. A direct breadth-first search also gives 23 as the unrestricted minimum length for this example. The example and its minimality can be checked separately with the Python code below.

<details>
<summary>Check the example and its length</summary>

```python
word = "UD" + "UUUDDDDD" + "UD" + "UDDDDD" + "UDDDD"
assert (word.count("U"), word.count("D")) == (7, 16)
x, gap = 27, 0
gaps = []
level = {x}
for move in word:
    assert 1 not in level
    level = {3*n+1 for n in level} | {n//2 for n in level if n % 2 == 0}
    if move == "U":
        x, gap = 3*x+1, gap+16
    else:
        assert x % 2 == 0
        x, gap = x//2, gap-7
    gaps.append(gap)
assert x == 1 and 1 in level and gap == 0 and min(gaps[:-1]) == 7
```

</details>

## The rectangle bound

Use the [weighted staircase](../../../Math/Shared/CollatzStaircase/README.md) of the word. Each $U$ contributes a row whose length counts the earlier halvings. Read these rows in reverse order. Number the columns from the left and rows from the top, both starting at zero. Give cell $(i,j)$ weight $2^i3^j$. If $z$ is twice the total weight, expanding the word from $x$ to $y$ gives

```math
3^a(2x+1)+z = 2^{b+1}y+1.
```

Cut the word after $u$ triple steps and $h$ halvings. The remaining $v=a-u$ triple steps each have at least $h$ earlier halvings. Consequently the diagram contains an $h$ by $v$ rectangle, giving

```math
z \ge 2\sum_{i=0}^{h-1}2^i\sum_{j=0}^{v-1}3^j=(2^h-1)(3^v-1).
```

For $h,v>0$ this implies $2^h3^v\le 3z$. A single sufficient condition for **every** interior cut to be strictly above the diagonal is

```math
0<3z<\min(3^a,2^b).
```

Indeed $2^h<3^u$ and $3^v<2^{b-h}$. Raising these inequalities to powers $v$ and $u$ gives $hv<u(b-h)$, or $ah<bu$. Cuts with $h=0$ or $v=0$ are immediate. The example from 27 shows that the sufficient condition is stronger than necessary.

## Finding a staircase of small relative weight

1. Reserve $r ≥ 8$ initial triple steps and $s ≥ 4$ final halvings. Density of the power ratios lets us arrange $A=3^r(2x+1)$ and $B=2^s y$ with $0.999 B<A<1.001 B$ and $B\equiv1\pmod3$. The congruence fixes the parity of $s$.
2. For the middle of the word set $P=3^i$, $Q=2^{j+1}$ and $X=QB-PA$. Take $i,j\ge4$ with $(B-1.435)/A<P/Q<(B-1.4345)/A$. This puts both $X/P$ and $X/Q$ strictly between $1.42$ and $1.45$. Also $X$ is odd and $X\equiv Q\pmod3$. The existing `offset_window` theorem for grid box $(190,195)$ gives a diagram of doubled weight $z=X+1$.
3. Adding the reserved moves enlarges the bounding rectangle without changing $z$. Now $a=r+i$, $b=s+j$ and the endpoint equation holds. Since $z<2\cdot3^i$ and $z<4\cdot2^j$, the reserved steps give $3z<\min(3^a,2^b)$. The count-preserving version of the staircase lemma recovers a legal word.

## Why the final counts can be coprime

The open interval for $P/Q$ scales to an open interval for $3^a/2^b$. Take logarithms. We need arbitrarily large coprime $a,b$ with $aL-bM$ in a prescribed open interval, where $L=\log 3$ and $M=\log 2$. By shrinking the interval and exchanging the two coordinates if necessary, take it positive.

Choose a tiny positive $\delta=mL-nM$ by irrationality of $L/M$. Divide $m,n$ by their gcd, which only shrinks $\delta$. Bézout's identity gives an integer pair satisfying $mb-na=1$. Adding any integer multiple of $(m,n)$ preserves this determinant and changes $T=aL-bM$ in steps of $\delta$. A step smaller than the interval length suffices to hit the interval. The determinant forces coprimality. Moreover

```math
a\delta=mT+M,\qquad b\delta=nT+L,
```

so both coordinates can be forced past any bound. This applies to the **total** counts, including the reserved moves.

## Limits of the result

- A nonempty square Catalan word has $a=b>0$ and always increases the starting value, since its linear factor is $(3/2)^a$ and its additive term is positive.
- Reversing the diagonal inequality forces a halving first when both moves occur. Every odd start is then excluded.
- Once a triple step occurs, the value is coprime to 3 and stays so. Pure halving accounts for any reachable multiples of 3.

## Lean verification

[Statement](Statement.lean) · [Geometry and obstructions](Geometry.lean) · [Coprime density](Density.lean) · [Proof](Proof.lean)

```lean
import Proofs.Collatz.RationalDyck.Proof

#check RelaxedCollatz.Dyck.reach
#check RelaxedCollatz.Dyck.reach_iff
#check RelaxedCollatz.Dyck.reach_minimal
#print axioms Proofs.Collatz.RationalDyck.proof
```

From the repository root, run `lake build Proofs.Collatz.RationalDyck.Proof` and `lake env leanchecker -v Proofs.Collatz.RationalDyck`. The proof uses the existing checked certificate and the interval estimates from [RelaxedToOne](../RelaxedToOne/Proof.lean). See the [license](../../../Math/Collatz/LICENSE) and [notice](../../../Math/Collatz/NOTICE) for the adapted sources.
