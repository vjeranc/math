# Four expressions determine the minimum price of 91

Suppose each 4 costs `p` and each 7 costs `q`. For **all nonnegative integer prices**, including zero, the minimum price of an expression for 91 is

```math
C_{91}(p,q)=\min\{6p,\ 2p+q,\ p+4q,\ 8q\}.
```

[Statement](Statement.lean) · [Proof](Proof.lean) · [Natural expression rules](../../../../Math/Digits/README.md)

This project varies the **prices** of two fixed literals. Compare [varying their values](../SquarePlusLiteral/README.md). Here the operations are addition, multiplication, natural powers, factorial and derangement `D`. Only literal occurrences carry a charge. In particular `D(4) = 9` costs exactly as much as 4.

| Fours | Sevens | Price | Expression for 91 |
|---:|---:|---|---|
| 6 | 0 | 6p | 4 × 4 × 4 + D(4) + D(4) + D(4) |
| 2 | 1 | 2p + q | (4 + D(4)) × 7 |
| 1 | 4 | p + 4q | (4 + 7) × 7 + 7 + 7 |
| 0 | 8 | 8q | 7 × 7 + (7 + 7 + 7) + (7 + 7 + 7) |

## Why there is no cheaper expression

Given an expression with `i` fours and `j` sevens, [`reprice`](../../../../Math/Digits/LiteralPrices.lean) evaluates its cost at the price pairs (1, 4) and (4, 1). Two verified tables of lower bounds give **i + 4j ≥ 6** and **4i + j ≥ 8**.

If `i = 0`, at least eight sevens are needed. If `i = 1`, at least four are needed. For `2 ≤ i ≤ 5`, at least one seven is needed. With six or more fours the first row is already affordable. In each case a row uses no more of either digit, so its price cannot be higher.

The theorem `Proofs.Expressions.Natural.LiteralPrices91.minimum_price_91` displays the formula directly. Run `lake build Proofs.Expressions.Natural.LiteralPrices91.Proof`. See [how the rules change the minimum for 91](../../CompareGrammars91/README.md).
