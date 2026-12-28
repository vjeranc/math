# Expressions over 4, 44 and 444 give exactly OEIS A078137

**Every integer from 24 onward is reachable.** Below 24, exactly 4, 8, 9, 12, 13, 16, 17, 18, 20, 21 and 22 are reachable.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Natural expression rules](../../../../Math/Digits/README.md)

Our question is which values the literals 4, 44 and 444 generate using addition, multiplication, natural powers, factorial and derangement `D`. The cost of a literal is its number of written digits. Here any finite cost is allowed.

## Why this is a sum-of-squares problem

The [alphabet theorem](../../../../Math/Shared/NaturalExpressions/Alphabet.lean) applies because 4 is the smallest literal and divides every other literal. It reduces the set of reachable values to nonempty sums of 4 and `D(4) = 9`.

```math
\{4a+9b : a,b\in\mathbb{N},\ a+b>0\}
= \left\{\sum_{i=1}^{k} r_i^2 : k\ge1,\ r_i\in\mathbb{N},\ r_i\ge2\right\}.
```

Both generators are squares. Every positive even square is a multiple of 4, and every odd square above one equals 9 plus a nonnegative multiple of 4. [Squares](../../../../Math/Digits/Squares.lean) proves both directions. The equality concerns reachability. For example, 24 needs six terms as a sum of 4s and 9s but only one digit as `4!`.

## The OEIS connection

Reinhard Zumkeller recorded the sums of squares in [A078137](https://oeis.org/A078137) and their positive complement in [A078135](https://oeis.org/A078135) in 2002. The expression grammar gives a separate description of those same sets. The twelve positive gaps are **1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19 and 23**. Zero is also unreachable because sums here must be nonempty.

In [A078135](https://oeis.org/A078135), Fung Cheok Yin observed that once 24 through 27 are covered, adding 4 covers every larger integer. In [A078137](https://oeis.org/A078137), Hieronymus Fischer gave the explicit coefficients used by [the Lean construction](../../../../Math/Digits/Semigroup.lean) for each integer at least 24.

```math
b=n\bmod 4,\qquad a=\lfloor n/4\rfloor-2b,\qquad n=4a+9b.
```

`Proofs.Expressions.Natural.SumsOfSquares.reachable_iff_sum_of_squares` and `missing_positive_iff` give the two OEIS characterizations. Run `lake build Proofs.Expressions.Natural.SumsOfSquares.Proof`.
