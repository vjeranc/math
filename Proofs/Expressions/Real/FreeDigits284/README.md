# How many freely chosen digits make 284?

**The minimum is three.** Concatenate 7 and 1, then multiply by 4 to get 71 × 4 = 284. The same lower bound holds for every number of the form **284 + 338954k** with natural `k`. The construction gives the matching upper bound for 284.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Decimal grammar](../../../../Math/Decimal/Grammar.lean)

This project varies the [three-fours puzzle](../../../../Math/ThreeFours/History.md) by allowing the choice of digits. Each written digit costs one. Digits may repeat. A digit `d` can mean `d`, `d/10` or `d/9` (a repeating decimal). Two digits may be concatenated with an optional decimal point and an optional repeating suffix. The operations are negation, square root, factorial, derangement, addition, subtraction, multiplication, division and real powers on their specified domains. Expression depth and intermediate magnitudes are unrestricted.

## Why one proof excludes an infinite family

1. An expression with at most two digits has at most one binary operation. The [separation theorem](../../../../Math/Shared/Graded.lean) lets us work forward from each digit and backward from the target.
2. [Seeds](../../../../Math/Decimal/Seeds.lean) and [Magnitudes](../../../../Math/Decimal/Magnitudes.lean) describe single-digit inputs with arbitrarily many square roots. The backward argument tracks [four residues modulo 338954](../../../../Math/Decimal/Targets.lean). Squaring preserves these residues, and no factorial or derangement reaches a target in the set.
3. [Separation](../../../../Math/Decimal/Separation.lean) excludes all binary combinations. It compares residues after clearing decimal denominators with a factor of 90 and uses [prime exponents at 31 and 71](../../../../Math/Decimal/Valuations.lean) for products, quotients and rational powers. The irrational exponent case uses the [Schanuel export](../../../../Exports/Schanuel/README.md).

The lower bound allows **any real number of magnitude below 100** as a two-digit literal. It therefore applies to every exact pair of digits, including two fours.

## Lean

`Proofs.Expressions.Real.FreeDigits284.proof` establishes both claims. The component theorems `no_two_digits_for_284_progression`, `missing_four`, `three_suffice` and `minimum_284` are in `ThreeFours.Decimal`.

After the [repository setup](../../../../README.md), run `lake build Proofs.Expressions.Real.FreeDigits284.Proof`. The [library guide](../../../../Math/Decimal/README.md) also covers exact inventories and the first gap for a single digit.
