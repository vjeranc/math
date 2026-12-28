# How many freely chosen digits make 284?

**The minimum is three.** Concatenate 7 and 1, then multiply by 4 to get 71 × 4 = 284. Even when the digits may be chosen freely and repeated, no pair suffices.

Each written digit costs one. A single digit d can mean d, d/10 or d/9 (a repeating decimal). Two digits can be concatenated, with an optional decimal point and an optional repeating suffix. The [exact inventory](Result.lean) counts each occurrence separately. The [operations](Rules.lean) are the same as in the [three fours puzzle](../Shared/RealFours.lean). They allow negation, square root, factorial, subfactorial, addition, subtraction, multiplication, division and real powers on their specified domains. There is no bound on expression depth or the size of intermediate values.

## Results

All theorem names below are in `ThreeFours.Decimal`.

- [`one_iff` and `first_gap`](Rules.lean) characterize the natural numbers obtainable with a single digit. Start with 0 through 9 and close under factorial and subfactorial. The first missing number is 10.
- [`missing_family`](Result.lean) rules out every 284 + 338954k for natural k at cost at most two. This holds even if a two-digit literal can denote **any real number of magnitude below 100**.
- [`missing_four`](Result.lean) specializes the lower bound for 284 to the original puzzle using only fours.
- [`minimum_284`](Result.lean) combines the lower bound with the exact three-digit witness. The upper bound uses freely chosen digits.

## Why one proof excludes an infinite family

A tree with at most two digits has at most one binary operation. The [shared separation theorem](../Shared/Graded.lean) lets us analyze the inputs to that operation forward and the target backward.

1. [Seeds](Seeds.lean) and [Magnitudes](Magnitudes.lean) describe the possible one-digit inputs, including arbitrarily nested square roots.
2. [Targets](Targets.lean) tracks magnitudes above 99 in four residue classes modulo 338954. Squaring preserves these classes, so they cover every step backward through a square root. No factorial or subfactorial lands in them.
3. [Separation](Separation.lean) excludes all binary combinations. For sums and differences the proof clears decimal denominators by scaling by 90 and checks a finite residue table. For products, quotients and rational powers it also compares [prime exponents at 31 and 71](Valuations.lean). The irrational exponent case uses the transcendence consequence of Schanuel's theorem supplied by `VerifiedSchanuel`.

After [preparing the external proof](../../README.md#checking-the-proofs), run `lake build Math.Decimal` from the repository root for the [full proof](../Decimal.lean). The one-digit results can be checked separately with `lake build Math.Decimal.Rules`.

## Exact inventories

[Shape](Shape.lean) proves `Shape.one_iff` and `Shape.two_iff` for any fixed inventory of one or two digits. It keeps signs and arbitrary square-root depths explicit and reduces the remaining unary iteration to a graph on natural numbers. The specialization `Shape.two_fours` connects this description back to the original real puzzle.
