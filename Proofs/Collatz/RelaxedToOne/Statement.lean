-- MathOverflow 216358, formulated for the relaxed path relation.
-- See ../../../Math/Collatz/LICENSE and ../../../Math/Collatz/NOTICE.
import Math.Collatz.Relaxed

/-- Every positive start has a finite relaxed Collatz path to one. -/
def Proofs.Collatz.RelaxedToOne.Statement : Prop :=
  ∀ n : ℕ, 0 < n → RelaxedCollatz.Reaches n 1
