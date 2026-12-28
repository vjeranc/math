# A166549 · Halvings before the first visit to 1

Suppose an ordinary Collatz path starting at $x>0$ first reaches 1 at step $K$. Write $h$ for the number of halving steps and $t$ for the number of $3x+1$ steps before that visit. Then

$$x3^t\le 2^h<2x3^t,\qquad h=\lceil\log_2(x3^t)\rceil.$$

[Statement](Statement.lean) · [Proof](Proof.lean) · [OEIS A166549](https://oeis.org/A166549)

`HalvingCount.first_hit` proves the formula for all terminating positive starts. `HalvingCount.a166549` specializes it to $x=2n-1$ with $n\ge1$. Both theorems assume a first visit to 1.

The [trajectory library](../../Math/Collatz/HalvingCount.lean) combines every tripling with its following halving. On an odd input $y$ this introduces a multiplicative factor $1+1/(3y)$. The proof bounds the product before the first entry into the range through 393,216 by a number strictly below $100/63$. A finite certificate bounds the remaining product by $126/100$. Their product is strictly below 2. Lean checks the finite bounds and the parity-word estimates.

Run `lake build Proofs.A166549.Proof` to check `Proofs.A166549.proof`.

The proof by @vjeranc uses the statement by @mradon1337. It credits [Nikzad, Frinkle and Bagherzadeh, Corollary 3.10](https://hexagonmath.org/2611.00033v1) and [Plasma AI’s rounded potentials](https://github.com/plasma-ai/collatz/blob/e501190a82635e166e47e06e713026508bd8f32d/paper/checks/half_arc.py). See the [license](../../Math/Collatz/LICENSE) and [notice](../../Math/Collatz/NOTICE).
