import Mathlib

/-! Integer coefficient bounds in a translated variable. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive
open Polynomial

/-- An upper bound on the sum of absolute coefficients in Y = X + m.
The arithmetic rules give a certificate without expanding the polynomial. -/
inductive Budget (m : ℕ) : ℚ[X] → ℕ → Prop where
  | const (z : ℤ) : Budget m (C (z : ℚ)) z.natAbs
  | centered : Budget m (X + C (m : ℚ)) 1
  | add {p q a b} : Budget m p a → Budget m q b → Budget m (p+q) (a+b)
  | sub {p q a b} : Budget m p a → Budget m q b → Budget m (p-q) (a+b)
  | mul {p q a b} : Budget m p a → Budget m q b → Budget m (p*q) (a*b)

variable {m a : ℕ} {p : ℚ[X]}

theorem Budget.integral (hp : Budget m p a) (x : ℕ) :
    ∃ z : ℤ, p.eval (x : ℚ) = z := by
  induction hp with
  | const z => exact ⟨z, by simp⟩
  | centered => exact ⟨(x : ℤ) + m, by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨z, hz⟩ := h₁
    obtain ⟨w, hw⟩ := h₂
    exact ⟨z+w, by simp [hz, hw]⟩
  | sub _ _ h₁ h₂ =>
    obtain ⟨z, hz⟩ := h₁
    obtain ⟨w, hw⟩ := h₂
    exact ⟨z-w, by simp [hz, hw]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨z, hz⟩ := h₁
    obtain ⟨w, hw⟩ := h₂
    exact ⟨z*w, by simp [hz, hw]⟩

/-- Peel off one coefficient. For a product use
`(z + Yp)q = zw + Y(pq + zq')` where `q = w + Yq'`. -/
theorem Budget.split (hp : Budget m p a) :
    ∃ (z : ℤ) (q : ℚ[X]) (b : ℕ), Budget m q b ∧ z.natAbs + b ≤ a ∧
      p = C (z : ℚ) + (X + C (m : ℚ)) * q := by
  induction hp with
  | const z =>
    refine ⟨z, _, _, .const 0, ?_, ?_⟩ <;> simp
  | centered =>
    refine ⟨0, _, _, .const 1, ?_, ?_⟩ <;> simp
  | add _ _ h₁ h₂ =>
    obtain ⟨z, p', a', hp', ha, ep⟩ := h₁
    obtain ⟨w, q', b', hq', hb, eq⟩ := h₂
    refine ⟨z+w, _, _, hp'.add hq', ?_, ?_⟩
    · have := Int.natAbs_add_le z w
      omega
    · rw [ep, eq, Int.cast_add, map_add]
      ring
  | sub _ _ h₁ h₂ =>
    obtain ⟨z, p', a', hp', ha, ep⟩ := h₁
    obtain ⟨w, q', b', hq', hb, eq⟩ := h₂
    refine ⟨z-w, _, _, hp'.sub hq', ?_, ?_⟩
    · have := Int.natAbs_sub_le z w
      omega
    · rw [ep, eq, Int.cast_sub, map_sub]
      ring
  | @mul p q a b _ hq h₁ h₂ =>
    obtain ⟨z, p', a', hp', ha, ep⟩ := h₁
    obtain ⟨w, q', b', hq', hb, eq⟩ := h₂
    refine ⟨z*w, _, _, (hp'.mul hq).add ((Budget.const z).mul hq'), ?_, ?_⟩
    · rw [Int.natAbs_mul]
      nlinarith [Nat.mul_le_mul_right b ha, Nat.mul_le_mul_left z.natAbs hb]
    · rw [ep, eq, Int.cast_mul, map_mul]
      ring

/-- At center zero, each ordinary coefficient is integral with absolute
value at most the budget. -/
theorem Budget.coeff {p : ℚ[X]} {a : ℕ} (h : Budget 0 p a) (n : ℕ) :
    ∃ z : ℤ, p.coeff n = z ∧ z.natAbs ≤ a := by
  induction n generalizing p a with
  | zero =>
    obtain ⟨z, q, b, _, hb, eq⟩ := h.split
    exact ⟨z, by simp [eq], by omega⟩
  | succ n ih =>
    obtain ⟨z, q, b, hq, hb, eq⟩ := h.split
    obtain ⟨w, hw, hw'⟩ := ih hq
    exact ⟨w, by rw [eq, coeff_add, coeff_C]; simp [coeff_X_mul, hw], by omega⟩

end RationalExpressions.Consecutive
