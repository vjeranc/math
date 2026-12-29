# The smallest number you cannot make from consecutive inputs

Start with **62, 63, 64, 65 and 66**. Use any subset, each number at most once, with addition, subtraction, multiplication, division and parentheses. Fractions are allowed. What is the smallest nonnegative integer you cannot make?

**The answer is 7.** Here is how to make every smaller number. Each row is a separate attempt.

| Output | One expression |
|---:|---|
| 0 | $(63-62)-(65-64)$ |
| 1 | $63-62$ |
| 2 | $64-62$ |
| 3 | $65-62$ |
| 4 | $66-62$ |
| 5 | $(64-62)+(66-63)$ |
| 6 | $(64-62)(66-63)$ |

Each expression uses only differences, so it still works if you add 1, 100 or any other integer to every input. The [exclusion proof](Stabilization/scripts/README.md) shows that no allowed expression gives 7 from this start onward.

## What changes when you move the starting number?

With five inputs, 7 is first missing when you start at 30. Move one step to 31 and the answer jumps to 22. Even at 61 you can still make $7=63/((64-61)(65-62))$. At 62, 7 disappears for good.

**First occurrence** asks when that answer first appears. **Permanent from** asks when it stops changing.

| Problem | Example inputs | First missing number | First occurrence | Permanent from |
|---|---|---:|---:|---:|
| [A143190 · four inputs](FourInputs/README.md) | 15 to 18 | **5** | 15 | 15 |
| [A071110 · five inputs](FiveInputs/README.md) | 62 to 66 | **7** | 30 | 62 |
| [A060316 · six inputs](SixInputs/README.md) | 207 to 212 | **13** | 83 | 207 |
| [A143191 · seven inputs](SevenInputs/README.md) | 1,854 to 1,860 | **29** | 249 | 1,854 |
| [A143192 · eight inputs](EightInputs/README.md) | 8,373 to 8,380 | **67** | 1,042 | 8,373 |
| [A143193 · nine inputs](NineInputs/README.md) | 83,747 to 83,755 | **134** | 3,002 | 83,747 |

Every start in this table is the smallest input. The [four-input](FourInputs/README.md) and [nine-input](NineInputs/README.md) OEIS tables number their rows one higher. The examples, first occurrences and permanent cutoffs above agree whether or not intermediate fractions are allowed. Earlier values can differ.

## Is there a closed formula?

**We have no closed formula for every term.** We do have one for the permanent cutoff in each of these six problems. Given the number of inputs $k$ and the eventual answer $t$, set $m=\lfloor(k-1)/2\rfloor$. Then

```math
C=1+t(k-m)^m-m.
```

For five inputs this gives $1+7\cdot3^2-2=62$. For every start at least 62, the answer is simply 7. The formula assumes you already know $t$. Finding $t$ from $k$ alone remains a separate problem.

## Which part did we prove?

- **For every fixed width**, Lean proves the answer eventually stops changing. From width four onward the formula above is a lower bound for the cutoff. [General theorem and explanation](Stabilization/README.md)
- **For every width from four onward**, Lean proves [all smaller targets remain available](IdentityRecovery/README.md) from the proposed cutoff. Only late hits of the first missing identity can postpone stabilization.
- **For any nesting of divisions**, Lean proves a [simultaneous divisibility test](PolynomialProbes/README.md). It can exclude families of trees when the product of the tested factors is too large.
- **For one varying input**, Lean proves the last possible start is exactly $C-1$ after forming disjoint differences, even with arbitrary arithmetic on them. [Proof and examples](MatchedInputs/README.md)
- **For these six widths**, Lean checks that every smaller number can always be made. It also checks that the proposed gap itself can still be made one start before the cutoff. [Shared expressions](Coverage.lean)
- **Outside Lean**, the [polynomial check](Stabilization/scripts/README.md) excludes the proposed gap at the cutoff and every later start. A [second check](Stabilization/scripts/first/README.md) determines its first occurrence.

The [common geometry](MatchedInputs/Translation.md) explains how disjoint differences arise from arbitrary trees. A [further argument](MatchedInputs/Affine.md) proves the exact last start at every width $k ≥ 11$ when the expression stays affine under a common shift of independent inputs.

**At every width from 11 onward**, the [same cutoff formula](MatchedInputs/Quotients.md) holds under either of two separate rules. Allow division only as the last operation, or allow division anywhere by expressions that stay constant. Each version uses its own eventual answer $t$. The proofs are outside Lean and require no width-specific exclusion.

[Sums of fractions over products of inputs](MatchedInputs/SplitDenominators.md) also satisfy the last-hit upper bound for $k ≥ 11$. This gives the exact cutoff for the union with either of those two rules.

For **all sufficiently large widths**, [sums of polynomial quotients](MatchedInputs/AlgebraicPoles.md) have the same formula with their own first missing identity, even with repeated or shared denominator roots. The proof is outside Lean and gives no explicit starting width. For arbitrary nested fractions, [a bound at any cut](PolynomialProbes/AnySubtree.md) and [a family with cubic denominators](PolynomialProbes/Nested.md) give further exclusions.

For the full grammar, equality at every width remains open. The [twelve-input obstruction](DegreeObstruction/README.md) shows that even an equivalent expression using different inputs cannot always remove extra degree loss within the same number of labels. The [example with fourteen inputs](MatchedInputs/Exceptional.md) shows how the degree argument can fail, and how a Lean-checked replacement repairs that example. A [two-input argument](MatchedInputs/TwoInputs.md) and a [bound using the degree of the target polynomial](Stabilization/RootBounds.md) narrow the remaining cases. Both are mathematical proofs outside Lean.
