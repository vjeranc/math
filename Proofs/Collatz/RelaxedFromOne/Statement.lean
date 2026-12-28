-- Adapted from the Left to Solve A125731 statement by @PieLord757.
-- See ../../../Math/Collatz/LICENSE and ../../../Math/Collatz/NOTICE.
import Math.Collatz.Steps

/-- For a positive target the shortest relaxed path from one exists exactly
when the target is coprime to three. The sequence uses -1 for unreachable inputs. -/
def Proofs.Collatz.RelaxedFromOne.Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (0 ≤ RelaxedCollatz.steps n ↔ ¬ 3 ∣ n) ∧ (RelaxedCollatz.steps n = -1 ↔ 3 ∣ n)
