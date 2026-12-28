-- Adapted from @mradon1337’s Left to Solve statement for A166549.
-- See ../../../Math/Collatz/LICENSE and ../../../Math/Collatz/NOTICE.
import Math.Collatz.HalvingCount

/-!
# OEIS A166549: halving steps of Collatz trajectories of odd numbers

Source: https://oeis.org/A166549
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of halving steps of the Collatz `3x+1` map needed to reach `1` from `2n-1`
(`0, 5, 4, 11, 13, 10, 7, 12, 9, 14, 6, 11, 16, 70, …`), and A075680(n) is the number of
tripling (`3x+1`) steps in the same trajectory. Conjecture (V. Barbera):
`a(n) = ceiling(log_2((2n-1) * 3^A075680(n)))`.

Conventions:
* The Collatz map is `x ↦ x/2` for even `x` and `x ↦ 3x+1` for odd `x`, iterated from
  `m = 2n-1` until the first time it reaches `1`; for `m = 1` there are no steps.
* The step count `K` is the least `K` with `collatz^[K] m = 1`. The statement is conditional
  on the trajectory reaching `1` (both sequences are only defined then), and it is stated for
  every such `K` that is minimal.
* Among the iterates `collatz^[i] m` for `i < K`, the halving steps are those at even values and
  the tripling steps those at odd values.
* `ceiling(log_2 x)` for a positive integer `x` is `Nat.clog 2 x`, the least `e` with
  `x ≤ 2^e`.
* The index is `n ≥ 1`.
-/

open HalvingCount

/-- Barbera's formula for a first hit of one, conditional on that hit. -/
def Proofs.Collatz.HalvingCount.Statement : Prop :=
  ∀ n K : ℕ, 1 ≤ n →
    collatz^[K] (2 * n - 1) = 1 → (∀ j < K, collatz^[j] (2 * n - 1) ≠ 1) →
      halvings (2 * n - 1) K = Nat.clog 2 ((2 * n - 1) * 3 ^ triplings (2 * n - 1) K)
