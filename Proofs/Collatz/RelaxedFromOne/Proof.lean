-- Adapted from @vjeranc, Left to Solve PR 368327. Reuses the relaxed path theorem.
-- See ../../../Math/Collatz/LICENSE and ../../../Math/Collatz/NOTICE.
import Proofs.Collatz.RelaxedFromOne.Statement
import Proofs.Collatz.RelaxedToOne.Proof

namespace RelaxedCollatz

theorem from_one_iff {n : ℕ} : Reaches 1 n ↔ ¬ 3 ∣ n := by
  refine ⟨?_,fun h => reach 1 n (by decide) (by omega) h⟩
  intro h
  induction h with
  | refl => decide
  | @tail x y _ hs ih =>
    rcases hs with e | ⟨⟨k,hk⟩,e⟩ <;> omega

theorem a125731 (n : ℕ) (hn : 1 ≤ n) (hu : ¬ 3 ∣ n) : 0 ≤ steps n := by
  have h := reachable_iff.mp (reach 1 n (by decide) hn hu)
  unfold steps
  rw [dite_eq_left h]
  exact Int.natCast_nonneg _

theorem unreachable (n : ℕ) (h : 3 ∣ n) : steps n = -1 := by
  unfold steps
  rw [dite_eq_right (fun p => (from_one_iff.mp (reachable_iff.mpr p)) h)]

end RelaxedCollatz

theorem Proofs.Collatz.RelaxedFromOne.proof : Proofs.Collatz.RelaxedFromOne.Statement := by
  intro n hn
  by_cases hu : 3 ∣ n
  · simp [hu, RelaxedCollatz.unreachable n hu]
  have h := RelaxedCollatz.a125731 n hn hu
  simp [hu, h, show RelaxedCollatz.steps n ≠ -1 by omega]

/-- The minimum path length from 1 is nonnegative for a positive target coprime to 3. -/
alias RelaxedCollatz.steps_nonneg_of_three_not_dvd := RelaxedCollatz.a125731
