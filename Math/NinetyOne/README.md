# The first gap is 91, and its minimum is four

Use the [real-valued rules](../ThreeFours/README.md#rules). A witness with exactly four fours is

$$\frac{4}{0.\overline{4}-0.4}+D(\sqrt{4})=90+1=91.$$

The repeating decimal is 4/9, the terminating decimal is 2/5, and the number of derangements of two objects is 1.

| Result in `ThreeFours.NinetyOne` | What it proves |
|---|---|
| [`upper` and `lower`](Cost.lean) | Four fours suffice and a representation needs at least three. |
| [`missing` and `cost`](Result.lean) | Three fours are impossible. Four is the least attainable cost. |
| [`first_missing`](Least.lean) | 91 is the least positive integer missing at cost three. |
| [`first_hundred_iff`](Least.lean) | For 1 ≤ n ≤ 100, a three-four expression exists exactly when n ≠ 91. |

## How the lower bound works

[Reduction91](Reduction91.lean) uses the same one-four and two-four analysis as the [infinite family](../ThreeFours/README.md). [Sharp](Sharp.lean) proves that a three-four expression would force one of two conditions.

- **`Cut 91`** gives a rational split of a repeated square of 91. [Reduction to products](Additive.lean), [low valuations](Low.lean) and [growth estimates](Last.lean) constrain the possible factors.
- **`Common`** records the case where irrational inputs share a radical and cancel. If the outer digit has zero or negative valuation at 199, [eight modular tests](High.lean) rule out this case. For positive valuation, [NoCommon](NoCommon.lean) uses growth and spacing bounds.

[Result](Result.lean) rules out both conditions. This includes arbitrary finite unary chains and irrational intermediate values. The [coverage proof](Coverage.lean) supplies the other 99 expressions independently of the lower bound.

Import [`Math.NinetyOne`](../NinetyOne.lean) after [setting up the project](../../README.md#checking-the-proofs). The related [4 and 7 price formula](../Digits/Quote.lean) uses a different grammar.
