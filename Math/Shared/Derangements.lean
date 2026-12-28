import Mathlib

set_option autoImplicit false

/-! Congruences and bounds used in both expression grammars. -/
namespace ThreeFours
open Nat

private theorem der_step (p n : ℕ) :
    (numDerangements (n+1) : ZMod p) =
      (n+1 : ZMod p) * numDerangements n - (-1)^n := by
  have h := congrArg (Int.cast : ℤ → ZMod p) (numDerangements_succ n)
  push_cast at h
  exact h

private theorem der_start (p b : ℕ) (hb : p ∣ b) :
    (numDerangements b : ZMod p) = (-1)^b := by
  cases b with
  | zero => simp
  | succ b =>
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hb
    push_cast at hz
    rw [der_step, hz, pow_succ]
    ring

theorem der_shift (p b k : ℕ) (hb : p ∣ b) :
    (numDerangements (b+k) : ZMod p) = (-1)^b * numDerangements k := by
  induction k with
  | zero => simp [der_start p b hb]
  | succ k ih =>
    rw [← Nat.add_assoc, der_step, der_step, ih, Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr hb, pow_add]
    ring

/-- Bounded computation of the derangement residues. -/
def derMod (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | k + 1 => ((k+1) * derMod p k + (if k%2=0 then p-1 else 1)) % p

theorem derMod_lt (p n : ℕ) (hp : 0 < p) : derMod p n < p := by
  cases n <;> rw [derMod] <;> exact Nat.mod_lt _ hp

theorem derMod_correct (p n : ℕ) (hp : 0 < p) :
    (derMod p n : ZMod p) = (numDerangements n : ZMod p) := by
  induction n with
  | zero => simp [derMod]
  | succ n ih =>
    rw [derMod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ih, der_step]
    push_cast
    split_ifs with h
    · rw [(Nat.even_iff.mpr h).neg_one_pow, Nat.cast_sub hp, ZMod.natCast_self]
      simp [sub_eq_add_neg]
    · rw [(show Odd n from Nat.odd_iff.mpr (by omega)).neg_one_pow]
      simp

theorem der_period (p n : ℕ) (hp : 0 < p) (he : Even p) :
    numDerangements n % p = derMod p (n%p) := by
  have h := der_shift p (p*(n/p)) (n%p) (dvd_mul_right _ _)
  have hh : (numDerangements n : ZMod p) = (derMod p (n%p) : ZMod p) := by
    rw [derMod_correct _ _ hp]
    simpa only [add_comm (p*(n/p)), Nat.mod_add_div, (he.mul_right _).neg_one_pow, one_mul] using h
  exact Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh) (Nat.mod_eq_of_lt (derMod_lt p (n%p) hp))

theorem tight {n : ℕ} (h : 5 ≤ n) :
    36*n.factorial ≤ 100*numDerangements n ∧ 100*numDerangements n ≤ 38*n.factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n < 7
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    obtain ⟨a,b⟩ := ih k (by omega) (by omega)
    obtain ⟨c,d⟩ := ih (k+1) (by omega) (by omega)
    have f : (k+2).factorial = (k+1)*(k.factorial+(k+1).factorial) := by
      rw [Nat.factorial_succ,Nat.factorial_succ]
      ring
    rw [f,numDerangements_add_two]
    constructor
    · rw [mul_left_comm 36,mul_left_comm 100 (k+1)]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [mul_left_comm 100,mul_left_comm 38 (k+1)]
      exact Nat.mul_le_mul_left _ (by omega)

theorem der_bounds {n : ℕ} (h : 3 ≤ n) :
    n.factorial ≤ 3 * numDerangements n ∧ 5 * numDerangements n ≤ 2 * n.factorial := by
  by_cases hn : 5 ≤ n
  · have := tight hn; omega
  interval_cases n <;> decide

end ThreeFours
