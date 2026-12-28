import Math.ThreeFours.Growth

set_option autoImplicit false

/-! A nontrivial positive derangement number cannot be a fourth power.
This reduces unbounded root depths in the first row to just 0 and 1. -/
namespace ThreeFours.QDomain.Der
open Nat
local notation "D" => numDerangements

theorem two_mod_eight {m : ℕ} (hm : 8 ≤ m) (hr : m%8 = 2) :
    ¬ IsSquare (D m) := by
  let b := m - 3
  have h7 : b % 8 = 7 := by dsimp [b]; omega
  have odd : Odd b := Nat.odd_iff.mpr (by omega)
  have hj : jacobiSym (-2) b = -1 := by
    rw [jacobiSym.at_neg_two odd, ZMod.χ₈'_nat_eq_if_mod_eight, Nat.odd_iff.mp odd, h7]
    decide
  have dvd : b ∣ D m + 2 := by
    have d : b ∣ D (m-2) := by
      obtain ⟨i,hi⟩ : ∃ i, m=i+4 := ⟨m-4,by omega⟩
      rw [show m-2=i+2 by omega,numDerangements_add_two,show b=i+1 by dsimp [b]; omega]
      exact dvd_mul_right _ _
    have c : b ∣ D (m-1)+1 := by
      rw [Cancel.der_odd (by omega),show m-1-1 = m-2 by omega]
      exact dvd_mul_of_dvd_right d _
    apply (Nat.dvd_add_iff_left (dvd_refl b)).mpr
    rw [Cancel.der_even (by omega : m%2=0),
      show m*D (m-1)+1+2+b = m*(D (m-1)+1) by rw [mul_add,mul_one]; dsimp [b]; omega]
    exact dvd_mul_of_dvd_right c _
  rintro ⟨n,e⟩
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  rw [e,Nat.cast_add,Nat.cast_mul] at z
  exact ⟨(n:ZMod b),by push_cast at z ⊢; exact (eq_neg_of_add_eq_zero_left z).symm⟩

theorem even_of_square {m : ℕ} (n : D m ≠ 0) (sq : IsSquare (D m)) : m%2 = 0 := by
  have := Cancel.derParity m
  by_contra h
  exact nonsquare n (by omega) sq

theorem fourth {m : ℕ} {a : ℚ} (ha : 0 < a) (e : a^4 = (D m:ℚ)) : D m = 1 := by
  have den := congrArg Rat.den e
  rw [Rat.den_pow,Rat.den_natCast,Nat.pow_eq_one] at den
  have ae : (a.num:ℚ) = a := (Rat.den_eq_one_iff _).mp (den.resolve_right (by decide))
  have an : 0 < a.num := by exact_mod_cast ae.trans_gt ha
  have en : a.num.toNat^4 = D m := by
    have eq : (a.num:ℚ)^4 = (D m:ℚ) := ae ▸ e
    have eq' : a.num^4 = (D m:ℤ) := by exact_mod_cast eq
    obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le an.le
    rw [hi] at eq' ⊢
    exact_mod_cast eq'
  have nz : D m ≠ 0 := by
    intro h; rw [h,Nat.cast_zero] at e; exact (pow_ne_zero _ ha.ne') e
  have sq : IsSquare (D m) := ⟨a.num.toNat^2,by rw [← en]; ring⟩
  have ev := even_of_square nz sq
  have md : D m % 16 = 1 := by
    have f : ∀ i : Fin 16, i.val^4 % 16 = 0 ∨ i.val^4 % 16 = 1 := by decide
    have h := f ⟨a.num.toNat%16,by omega⟩
    change (a.num.toNat%16)^4%16 = 0 ∨ (a.num.toNat%16)^4%16 = 1 at h
    rw [← Nat.pow_mod,en] at h
    have := Cancel.derParity m
    omega
  rw [der_period 16 m (by decide) (by decide)] at md
  have table : ∀ i : Fin 16, derMod 16 i.val = 1 → i.val % 8 = 0 ∨ i.val % 8 = 2 := by decide
  have h : m%8=0 ∨ m%8=2 := by simpa using table ⟨m%16,by omega⟩ md
  by_cases lg : 8 ≤ m
  · rcases h with h|h
    · exact (der_zero_mod_eight lg h sq).elim
    · exact (two_mod_eight lg h sq).elim
  obtain rfl|rfl : m=0 ∨ m=2 := by omega
  all_goals decide

theorem depths {m s : ℕ} {B : ℚ} (hb : 0 < B) (e : B^(2^s:ℕ) = (D m:ℚ)) :
    B = D m ∨ (B^2 = (D m:ℚ) ∧ m%2=0) := by
  match s with
  | 0 => exact .inl (by simpa using e)
  | 1 =>
    have f : B^2 = (D m:ℚ) := by simpa using e
    have n : D m ≠ 0 := by
      intro h; rw [h,Nat.cast_zero] at f; exact (pow_ne_zero _ hb.ne') f
    exact .inr ⟨f,even_of_square n (Rat.isSquare_natCast_iff.mp ⟨_,by rw [← f,sq]⟩)⟩
  | s+2 =>
    have u := e
    rw [pow_add,pow_mul] at u
    have one := fourth (pow_pos hb (2^s:ℕ)) u
    left
    rw [one,Nat.cast_one] at e ⊢
    exact (pow_left_inj₀ hb.le zero_le_one (by positivity : (2^ (s+2):ℕ) ≠ 0)).mp
      (by rw [e,one_pow])

end ThreeFours.QDomain.Der
