-- Adapted from the Left to Solve A109732 statement, PR 368316.
-- See ../../../Math/Collatz/LICENSE and ../../../Math/Collatz/NOTICE.
import Math.Collatz.Inverse

/-- Van der Poorten's reduction and the generation of all positive odd numbers. -/
def Proofs.Collatz.OddGeneration.Statement : Prop :=
  (∀ n : ℕ, 1 ≤ n → InverseCollatz.ReachesOne n) ∧
  (∀ m : ℕ, Odd m → InverseCollatz.Generated m)
