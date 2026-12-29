# What information determines a minimum?

A fixed number of leading bits, the exact bit length and any fixed collection of residues can all agree for arbitrarily large integers whose minimum costs are **one and two**. The proof also gives limits on bit queries and on finite summaries of expression trees.

[Statement](Statement.lean) · [Proof](Proof.lean) · [Real grammar](../../../../Math/Shared/RealFours.lean)

The [minimum table](../MinimumTable/README.md) uses residue tests to certify lower bounds. This result asks how far those tests and simple summaries of the input could go on their own.

## Observing the target

- **Bits.** For a one-four integer $n ≥ 265$, a certificate based on the input length and [selected bit positions](../../../../Math/FourCountBounds/Prefix.lean) must inspect every bit below the leading one. Flipping any skipped bit preserves the length and changes the answer by the [one-four gap theorem](../../../../Math/ThreeFours/Unary.lean). Theorems `required_bits`, `read_all` and `no_constant_bit_query_bound` give the required positions and the resulting unbounded query count.
- **Prefixes and residues.** For any modulus $m>0$, choose a one-four factorial $u$ divisible by $m$. Take a much larger one-four value $x$ so the interval of inputs sharing its leading bits has width greater than $2u$. One of $x-u$ and $x+u$ stays in that interval. It costs two fours and cannot cost one. Theorem `equal_prefix_and_residue_different_minima` handles finitely many moduli by taking their product.

## Observing the expression

For a fixed target $n ≥ 2$, `Contexts.no_finite_recognizer` rules out any finite summary that recognizes equality to $n$ and preserves equal states under adding one and taking square roots. The [expression fragment](../../../../Math/FourCountBounds/Contexts.lean) starts at $D(\sqrt4)=1$. Given two distinct positive integers $i,j$, add $n^{2^i}-i$ to both and apply $i$ square roots. Only the first result is $n$, so the original states must differ.

These results concern the stated observation models. They leave open other algorithms for computing minima.

Run `lake build Proofs.Expressions.Real.FiniteSummaryLimits.Proof` to check `Proofs.Expressions.Real.FiniteSummaryLimits.proof`.
