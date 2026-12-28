import Math.FourCountBounds.BatchLogic
import VerifiedSchanuel

namespace ThreeFours.Batch
open QDomain
variable {n : ℕ}

theorem Tested.exclude (h : Tested n) : ¬Writes 2 (n:ℝ) :=
  h.exclude_of_schanuel OAI.NumberTheory.Transcendence.schanuel

theorem Tested.lower (h : Tested n) {j : ℕ} (w : Writes j (n:ℝ)) : 3 ≤ j := by
  have pos := w.positive
  by_contra! e
  obtain rfl|rfl : j = 1 ∨ j = 2 := by omega
  · apply h.exclude
    simpa using w.mul one_digit_one
  exact h.exclude w

#print axioms Tested.lower
end ThreeFours.Batch
