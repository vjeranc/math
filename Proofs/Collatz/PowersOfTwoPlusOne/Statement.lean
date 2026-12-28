-- Adapted from @eltociear’s inductive formulation in Left to Solve PR 369115.
-- See ../../../Math/Collatz/LICENSE and ../../../Math/Collatz/NOTICE.
import Math.Collatz.Inverse

/-- Every positive input reduces to one, so each power of two plus one
with positive exponent occurs in the generation closure. -/
def Proofs.Collatz.PowersOfTwoPlusOne.Statement : Prop :=
  (∀ n : ℕ, 0 < n → InverseCollatz.ReducesToOne n) ∧
  (∀ n : ℕ, 1 ≤ n → InverseCollatz.Generated (2^n+1))
