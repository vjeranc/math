# The price of 91 with literals 4 and 7

If each 4 costs `p` and each 7 costs `q`, the least price of an expression for 91 is **min(6p, 2p + q, p + 4q, 8q)**. This holds for all nonnegative integer prices, including zero.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Grammar](../../Math/Shared/NaturalExpressions/Tree.lean)

The allowed operations are addition, multiplication, natural exponentiation, factorial and derangement `D`. Only literal occurrences cost anything. Each row gives a way to make 91 using `D(4) = 9`.

| Fours | Sevens | Price | Expression |
|---:|---:|---|---|
| 6 | 0 | 6p | 4 × 4 × 4 + D(4) + D(4) + D(4) |
| 2 | 1 | 2p + q | (4 + D(4)) × 7 |
| 1 | 4 | p + 4q | (4 + 7) × 7 + 7 + 7 |
| 0 | 8 | 8q | 7 × 7 + (7 + 7 + 7) + (7 + 7 + 7) |

## Why four expressions suffice

For any tree with `i` fours and `j` sevens, [`reprice`](../../Math/Digits/Quote.lean) evaluates its cost under two price assignments. The proof checks a table of lower bounds for each assignment. At 91 these give **i + 4j ≥ 6** and **4i + j ≥ 8**.

Every nonnegative integer pair satisfying both inequalities uses at least as many fours and at least as many sevens as one row of the table. That row is therefore no more expensive at any nonnegative prices.

The Lean theorem `Proofs.LiteralPrices91.proof` uses `ThreeFours.Quotient.Letters.Choice.price91`. Run `lake build Proofs.LiteralPrices91.Proof` from the repository root. See also [91 with only fours and real operations](../NinetyOne/README.md).
