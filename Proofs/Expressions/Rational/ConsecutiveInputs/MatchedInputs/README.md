# The last start when one input still varies

With five inputs, you can make 7 at start **61** by taking

```math
\frac{x+2}{((x+3)-x)((x+4)-(x+1))}=\frac{x+2}{9}.
```

Both differences stay fixed as $x$ moves. Can we beat 61 by rearranging the operations, adding fractions, or dividing by a complicated expression in the differences?

**No.** As long as one input is left after forming disjoint differences, 61 is the last possible start for 7. The same argument works for every width and every target that cannot be made identically.

[Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [What is a permanent cutoff?](../Stabilization/README.md)

## The formula

Consider $k ≥ 4$ consecutive inputs $x,x+1,\ldots,x+k-1$. Each is available at most once. Choose any set of disjoint pairs, subtract the members of each pair, and keep one other input $x+j$. Combine these operands in any order with $+,-,\times,/$ and parentheses. Fractions are allowed. A target $t$ is a **missing identity** if no legal expression in the full grammar gives $t$ identically as a rational function.

For every such $t$, set $m=\lfloor(k-1)/2\rfloor$ and $d=k-m$. The maximum start in this class is exactly

```math
x_{\max}=t d^m-m.
```

At that start, divide $x+m$ by each of the $m$ differences $(x+i+d)-(x+i)$ for $0\le i<m$. For $k=5$ this gives $7\cdot3^2-2=61$. For $k=11$ and $t=929$ it gives $929\cdot6^5-5=7{,}223{,}899$. The width-eleven conclusion here concerns this class of expressions. The theorem takes the missing-identity condition as a hypothesis.

## Why arbitrary arithmetic cannot do better

1. **Solve for the remaining input.** Follow the path from the target back to $x+j$. For instance, if $a/(x+j-b)=t$, then $x+j=b+a/t$. Each sibling on this path is constant, and each occurs only once. If a zero erased the dependence on $x+j$, any successful output would be an identity. The [Lean argument](../../../../../Math/RationalExpressions/Consecutive/OneInput.lean) uses two different defined values to rule that out.
2. **Bound the numerator.** Give an integer of magnitude $a$ the bound $\max(2,a)$. A fraction with bound $B$ has a representation $p/q$ with $|p|\le B$ and $2|q|\le B$. Combining two fractions multiplies their bounds. Even for a sum, each of the two cross products uses at most half the new bound. This [fraction lemma](../../../../../Math/RationalExpressions/Grammar.lean) is also used for repeated operands.
3. **Fit those bounds into the window.** For lengths $\ell_i$ the [matching theorem](../../../../../Math/RationalExpressions/Consecutive/Matching.lean) gives $\prod_i\max(2,\ell_i)\le d^m$, even if there are fewer than $m$ pairs. If the unused offset $j$ is below $m$, the inequality is strict. The product is an integer, so we lose at least one full unit.
4. **Account for the offset.** The first two steps give $x+j\le t\prod_i\max(2,\ell_i)$. For $j ≥ m$ this suffices. For $j<m$ the lost unit costs at least $t ≥ k$, since every positive integer below $k$ is a single difference.

Lean calls the more general condition [Tree.Matched](../../../../../Math/RationalExpressions/Consecutive/OneInput.lean). It allows any fixed subexpressions along the path whose combined fraction bound fits a matching that leaves $j$ free. They need only be constant where defined.

## Cancellations that also fit the bound

For example, $(x+1)(x+4)-x(x+5)=4$ is constant. Pairing offsets $1,4$ with $0,5$ in reverse order gives two distances of 4. Their product 16 bounds the magnitude of the constant.

More generally, suppose two products of equally many distinct inputs differ by a constant $c$. Evaluate at the negative of one offset from the first product. The first product vanishes, so the product of the distances from that offset to the second group is $|c|$. This holds for every row of the distance matrix. The cyclic matchings partition that matrix. Their products therefore have geometric mean $|c|$, so one of them reaches at least $|c|$. The [Lean proof](../../../../../Math/RationalExpressions/Consecutive/ConstantProducts.lean) keeps track of the exact offsets used.

## What if many leading terms cancel?

Two triples can give $Y_0Y_4Y_5-Y_1Y_2Y_6=-12$ when $Y_i=X+i$. A [larger example with fractions](Exceptional.md) loses eight degrees and explains why simply counting labels can fail. Lean verifies a [replacement](Cancellation.lean) that frees two inputs in this example, even inside another expression.

For $k ≥ 11$ the [cutoff proof for two division rules](Quotients.md) handles arbitrarily large degree drops. One rule allows a single final division, the other allows divisions anywhere by expressions that stay constant. Each rule has its own first missing identity. Under either rule the formula gives the **permanent cutoff**, including the continued availability of smaller targets.

## What remains open

The [recovery theorem](../IdentityRecovery/README.md) proves in Lean that all smaller targets stay available. The [formal statement](Statement.lean) now has one remaining condition. No **unmatched** tree may produce the first missing identity from the proposed cutoff onward.

A [twelve-input example](../DegreeObstruction/README.md) shows that we cannot always lower the numerator degree by rewriting a tree on its own labels. The unrestricted proof needs to exploit some property of late hits, or work directly with the cancellations.

## How the results fit together

The [geometry of a common translation](Translation.md) gives a basis for the polynomial equation of every tree. It explains why disjoint differences appear and how to tell when cancellation relies on the particular offsets. For a first example, $y_0y_3-y_1y_2$ becomes $-2$ with offsets $(0,1,2,3)$ and $2X+3$ with offsets $(1,0,2,3)$.

The following results are mathematical arguments outside Lean.

- [Two varying inputs](TwoInputs.md) proves the same upper bound for $k ≥ 11$ when two inputs remain alongside disjoint differences. A width-eight example explains why it matters that $t$ is a missing identity.
- [Sums of fractions with moving denominators](SplitDenominators.md) proves the same last-hit upper bound for $k ≥ 11$ when the numerators are arbitrary polynomial trees and the denominators are disjoint products of inputs. This includes the twelve-input example.
- [Sums over arbitrary polynomial denominators](AlgebraicPoles.md) gives the exact cutoff for that rule for all sufficiently large widths. Its degree condition also covers some sums of nested fractions.
- [Tests at many points](../PolynomialProbes/README.md) use a Lean theorem for any nested tree. The applications include [a quadratic bound at any edge](../PolynomialProbes/AnySubtree.md), [translated factors](../PolynomialProbes/TranslatedFactors.md), [cubic denominators](../PolynomialProbes/Nested.md) and [constant numerators inside arbitrary trees](NestedBlocks.md).
- [Two products](Products.md) allows two disjoint products of any sizes alongside the differences for $k ≥ 11$. Matching the distances at negative offsets controls the last hit without counting cancelled coefficients.
- [Central evaluations and interpolation](Entropy.md) allow arbitrary nesting of divisions. They prove the last-hit bound for raw denominator degree at most $m$ and numerator degree at most $m+2$ at odd widths from 11 and even widths from 44. Section 8 enlarges this range for target polynomials of degree at least four. [Section 9](Entropy.md#9-how-much-cancellation-could-still-matter) bounds the degree loss needed at any width from 44 onward. At width 100 a late division by zero would require a loss of at least 61 degrees.
- [Affine rational functions](Affine.md) proves the exact last start for $k ≥ 11$ whenever the **value** stays affine under simultaneous translation of independent inputs. This includes cancellations of quadratic products.
- [Generic degree](Degree.md) gives a one-pass calculation over a tree. [The number of moving factors](Support.md) explains why one extra factor per four moving inputs is the sharp rate for generic cancellation. It gives a finite test for how many more degrees a late hit must lose on the actual offsets.
- [Scaling all the offsets](Scaling.md) identifies the extremal scaling exponent for homogeneous expressions of linear growth. It proves the bound for every tree attaining that exponent, including some with no visible pairs.
- [Bounds for every tree](../Stabilization/RootBounds.md) gives an explicit upper bound on the permanent cutoff. At widths $k ≥ 13$, a counterexample to the sharp formula must involve a nonzero polynomial of degree below $\lfloor k/2\rfloor$.

The [width-specific checks](../Stabilization/scripts/README.md) still serve a purpose. They cover all the other ways that several moving inputs can cancel.
