import Math.Shared.Derangements

/-! A derangement divisible by a positive power of 91 has a large quotient,
apart from the single small case D(8) = 91 * 163. -/
namespace ThreeFours.NinetyOne.Ratio
open Nat
set_option autoImplicit false
set_option maxHeartbeats 3000000
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "D" => numDerangements
variable {k n b : ℕ}

/-- The valuation at 7 sees only the explicit factor n-1. -/
theorem seven {n : ℕ} (hn : 2 ≤ n) (d : 7 ∣ D n) :
    padicValNat 7 (D n) = padicValNat 7 (n-1) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  have r : (j+2)%14=1 ∨ (j+2)%14=8 := by
    have s : ∀ i : Fin 14, 7 ∣ derMod 14 i.val → i.val=1 ∨ i.val=8 := by decide +kernel
    exact s ⟨(j+2)%14,by omega⟩ (by
      change 7 ∣ derMod 14 ((j+2)%14)
      rw [← der_period _ _ (by decide) (by decide)]
      exact (Nat.dvd_mod_iff (by decide : 7 ∣ 14)).mpr d)
  have u : ¬7 ∣ D j + D (j+1) := by
    rw [← (Nat.dvd_mod_iff (by decide : 7 ∣ 14)),Nat.add_mod,
      der_period 14 _ (by decide) (by decide),der_period 14 _ (by decide) (by decide)]
    rcases r with r|r
    · rw [show j%14=13 by omega,show (j+1)%14=0 by omega]; decide +kernel
    · rw [show j%14=6 by omega,show (j+1)%14=7 by omega]; decide +kernel
  rw [numDerangements_add_two,padicValNat.mul (by omega) (by intro h; rw [h] at u; simp at u),
    padicValNat.eq_zero_of_not_dvd u,add_zero]
  rfl

theorem skip (hn : 20 ≤ n) (le : 91^k ≤ n^3) :
    91^k * (n-4).factorial < D n := by
  have f : 3*91^k < n*(n-1)*(n-2)*(n-3) := by
    have a := Nat.pow_le_pow_left (show 4*n ≤ 5*(n-3) by omega) 3
    have b := Nat.mul_le_mul_right ((n-3)^3) hn
    have c := Nat.mul_le_mul_left n (Nat.mul_le_mul_right (n-3)
      (Nat.mul_le_mul (show n-3 ≤ n-1 by omega) (show n-3 ≤ n-2 by omega)))
    nlinarith only [a,b,c,le,pow_pos (by omega : 0 < n-3) 3]
  have z := Nat.mul_lt_mul_of_pos_right f (Nat.factorial_pos (n-4))
  have e : n*(n-1)*(n-2)*(n-3)*(n-4).factorial = n.factorial := by
    obtain ⟨j,rfl⟩ : ∃ j, n=j+4 := ⟨n-4,by omega⟩
    rw [factorial_succ (j+3),factorial_succ (j+2),factorial_succ (j+1),factorial_succ j]
    simp only [Nat.add_sub_cancel,mul_assoc]
    rfl
  rw [e,mul_assoc] at z
  have := der_bounds (show 3 ≤ n by omega)
  omega

theorem gap (hk : 0 < k) (hb : 0 < b) (e : D n = 91^k * b) :
    b = 163 ∨ (20 ≤ n ∧ (n-4).factorial < b) := by
  have d : 91 ∣ D n := by rw [e]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _
  have hn : 2 ≤ n := by
    have l := Nat.le_of_dvd (show 0 < D n by rw [e]; positivity) d
    by_contra! h
    interval_cases n <;> revert l <;> decide
  have v := seven hn (dvd_trans (by decide : 7 ∣ 91) d)
  have bd : 7^k ≤ n := by
    rw [e,padicValNat.mul (by positivity) hb.ne',padicValNat.pow,
      show padicValNat 7 91 = 1 by decide +kernel,mul_one] at v
    exact (Nat.pow_le_pow_right (by decide : 0 < 7) (show k ≤ padicValNat 7 (n-1) by omega)).trans
      ((Nat.le_of_dvd (by omega : 0 < n-1) pow_padicValNat_dvd).trans (by omega))
  by_cases big : 20 ≤ n
  · have u : 91^k ≤ n^3 := by
      apply le_trans _ (Nat.pow_le_pow_left bd 3)
      rw [← pow_mul,mul_comm k,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    refine .inr ⟨big,?_⟩
    have f := skip big u
    rw [e] at f
    exact lt_of_mul_lt_mul_left' f
  have kl : k < 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 7)).mp (by norm_num; omega)
  have z : ∀ i : Fin 20, 2 ≤ i.val → 91 ∣ D i.val → i.val = 8 := by decide +kernel
  have y : n=8 := z ⟨n,by omega⟩ hn d
  rw [y,show k=1 by omega,pow_one,show D 8 = 14833 by decide] at e
  left; omega

end ThreeFours.NinetyOne.Ratio
