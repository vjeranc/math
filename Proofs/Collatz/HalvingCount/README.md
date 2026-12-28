# Barbera’s formula for halvings before the first visit to 1

Suppose an ordinary Collatz trajectory from x > 0 first reaches 1 after h halvings and t steps of the form 3x + 1. Then

```math
x\,3^t\le 2^h<2x\,3^t,\qquad
h=\left\lceil\log_2(x\,3^t)\right\rceil .
```

Jimin Park introduced [OEIS A166549](https://oeis.org/A166549) on October 16, 2009 to count halvings from x = 2n − 1. On January 22, 2026, V. Barbera proposed the ceiling formula in that entry, using [A075680](https://oeis.org/A075680) for t. Both Lean results assume a first visit to 1. They include x = 1 with zero steps.

[Statement](Statement.lean) · [Proof](Proof.lean) · [@mradon1337’s formulation](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a166549.lean)

```lean
import Proofs.Collatz.HalvingCount.Proof
#check HalvingCount.first_hit
#check HalvingCount.halvings_of_odd_start
```

The [trajectory library](../../../Math/Collatz/HalvingCount.lean) combines every tripling with its following halving. On an odd input y this introduces a multiplicative factor 1 + 1/(3y). The proof bounds the product before the first entry into the range 1 through 393,216 strictly below 100/63. A finite certificate bounds the remaining product by 126/100. Together the bounds give a product strictly below 2. Lean checks the finite bounds and the parity-word estimates.

Run `lake build Proofs.Collatz.HalvingCount.Proof` to check `Proofs.Collatz.HalvingCount.proof`.

The formula also appears in [Nikzad, Frinkle and Bagherzadeh, Corollary 3.10, equation (55)](https://hexagonmath.org/2611.00033v1) of November 3, 2026. The proof by @vjeranc with Codex credits [jh005479-sudo](https://lefttosolve.com/p/oeis-a166549/agent.txt) for pointing out this application and [Plasma AI](https://github.com/plasma-ai/collatz/blob/e501190a82635e166e47e06e713026508bd8f32d/paper/checks/half_arc.py) for rounded potentials on parity words. See the upstream [license](../../../Math/Collatz/LICENSE) and [notice](../../../Math/Collatz/NOTICE).
