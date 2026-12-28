import Mathlib

namespace ThreeFours
open Nat

/-- A nontrivial factorial ratio prime to 3 contains at most two consecutive factors. -/
theorem short_factorial_ratio {a b T : ℕ} (h : a.factorial = T*b.factorial)
    (ht : 1 < T) (hu : ¬3 ∣ T) :
    (a = b+1 ∧ T = a) ∨ (a = b+2 ∧ T = a*(a-1)) := by
  have l : b < a := by
    by_contra! hle
    have := Nat.factorial_le hle
    have := Nat.mul_lt_mul_of_pos_right (show 1 < T by omega) (Nat.factorial_pos b)
    omega
  have s : a < b+3 := by
    by_contra! hge
    have e : 3 ∣ (b+3)*(b+2)*(b+1) := by
      have : 3 ∣ b+3 ∨ 3 ∣ b+2 ∨ 3 ∣ b+1 := by omega
      rcases this with z|z|z
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left z _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right z _) _
      · exact dvd_mul_of_dvd_right z _
    have d := Nat.factorial_dvd_factorial hge
    rw [factorial_succ,factorial_succ,factorial_succ,← mul_assoc,← mul_assoc,h] at d
    exact hu (dvd_trans e (Nat.dvd_of_mul_dvd_mul_right (Nat.factorial_pos _) d))
  obtain rfl|rfl : a = b+1 ∨ a = b+2 := by omega
  · rw [factorial_succ] at h
    exact .inl ⟨rfl,(Nat.mul_right_cancel (Nat.factorial_pos _) h).symm⟩
  · rw [factorial_succ,factorial_succ,← mul_assoc] at h
    exact .inr ⟨rfl,(Nat.mul_right_cancel (Nat.factorial_pos _) h).symm⟩

end ThreeFours
