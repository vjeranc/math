import Mathlib.Combinatorics.HalesJewett
import Mathlib.Tactic.Ring

namespace Knuth

/-- The arithmetic progression used to cancel the low-degree Taylor terms.
Color the positive multiples of B. Both the common difference and the first
term are at least B, even when the desired length is one. -/
theorem progression {κ : Type*} [Finite κ] (C : ℕ → κ) (L B : ℕ) (hB : 0 < B) :
    ∃ a h : ℕ, B ≤ a ∧ 0 < h ∧ B ≤ h ∧ B ∣ a ∧ B ∣ h ∧
      ∀ j ≤ L, C (a + j*h) = C a := by
  obtain ⟨d,hd,b,t,ht⟩ := Combinatorics.exists_mono_homothetic_copy
    (Finset.range (L+1)) (fun k : ℕ => C (B*(k+1)))
  refine ⟨B*(b+1), B*d, Nat.le_mul_of_pos_right _ (by omega),
    Nat.mul_pos hB hd, Nat.le_mul_of_pos_right _ hd, dvd_mul_right _ _, dvd_mul_right _ _, ?_⟩
  intro j hj
  have H := ht j (Finset.mem_range.mpr (by omega))
  have H0 := ht 0 (Finset.mem_range.mpr (by omega))
  change C (B*(d*j+b+1)) = t at H
  change C (B*(d*0+b+1)) = t at H0
  simp only [mul_zero, zero_add] at H0
  rw [show B*(b+1)+j*(B*d) = B*(d*j+b+1) by ring]
  exact H.trans H0.symm

end Knuth
