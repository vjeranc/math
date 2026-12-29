import Mathlib

/-! Divisibility tests for reaching an integer from a rational expression.
Along a path from a subtree to the root, fixing the other operand of each
arithmetic operation gives a fractional linear map. The tests below apply
to the resulting map wherever the original intermediate divisions are defined. -/
set_option autoImplicit false

namespace RationalExpressions

variable {A B C D p q : ℤ}

/-- If a linear fractional map sends a primitive input to an integer,
the denominator at that input must divide the determinant. -/
theorem denominator_dvd_det (hpq : IsCoprime p q)
    (h : C*p + D*q ∣ A*p + B*q) :
    C*p + D*q ∣ A*D - B*C := by
  obtain ⟨s,t,u⟩ := hpq
  obtain ⟨z,hz⟩ := h
  refine ⟨s*(D*z-B) + t*(A-C*z), ?_⟩
  linear_combination -(A*D-B*C)*u + (s*D-t*C)*hz

/-- A common factor in the denominator row may be removed from both
the row and the determinant. In particular g can be the row gcd. -/
theorem normalized_denominator_dvd_det {g c d : ℤ} (hpq : IsCoprime p q)
    (h : g*c*p + g*d*q ∣ A*p + B*q) :
    c*p + d*q ∣ A*d - B*c := by
  apply denominator_dvd_det hpq
  rw [mul_assoc, mul_assoc g d, ← mul_add] at h
  exact dvd_trans (dvd_mul_left _ _) h

/-- For a primitive denominator row the test is also sufficient. -/
theorem denominator_dvd_det_iff (hpq : IsCoprime p q) (hCD : IsCoprime C D) :
    C*p + D*q ∣ A*p + B*q ↔ C*p + D*q ∣ A*D - B*C := by
  refine ⟨denominator_dvd_det hpq, fun h => ?_⟩
  have ht : p*C + q*D ∣ B*C + (-A)*D := by
    rw [mul_comm p, mul_comm q, neg_mul, ← sub_eq_add_neg, ← neg_sub, dvd_neg]
    exact h
  simpa only [mul_comm p, mul_comm q, neg_mul, sub_neg_eq_add, add_comm (B*q)]
    using denominator_dvd_det hCD ht

/-- The nonzero denominator is explicit because division on ℚ is total in Lean. -/
theorem integer_quotient_iff {a d : ℤ} (hd : d ≠ 0) :
    (∃ z : ℤ, (a : ℚ) / d = z) ↔ d ∣ a := by
  have hn : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z, ?_⟩
    rw [mul_comm]
    exact_mod_cast (div_eq_iff hn).mp h
  · rintro ⟨z,rfl⟩
    exact ⟨z, by push_cast; exact mul_div_cancel_left₀ _ hn⟩

/-- A nonsingular map taking integer values confines the input to
finitely many parallel lines. The admissible offsets are signed divisors
of the determinant after the row factor g has been removed. -/
theorem mobius_integer_filter {g c d : ℤ} (hpq : IsCoprime p q)
    (hn : g*c*p + g*d*q ≠ 0) (hdet : A*d - B*c ≠ 0)
    (hit : ∃ z : ℤ, ((A*p + B*q : ℤ) : ℚ) / (g*c*p + g*d*q : ℤ) = z) :
    c*p + d*q ∣ A*d - B*c ∧ |c*p + d*q| ≤ |A*d - B*c| := by
  have h := normalized_denominator_dvd_det hpq ((integer_quotient_iff hn).mp hit)
  exact ⟨h, abs_le.mpr ⟨neg_le.mp (Int.le_abs_of_dvd hdet (neg_dvd.mpr h)),
    Int.le_abs_of_dvd hdet h⟩⟩

theorem mobius_integer_iff (hpq : IsCoprime p q) (hCD : IsCoprime C D)
    (hn : C*p + D*q ≠ 0) :
    (∃ z : ℤ, ((A*p + B*q : ℤ) : ℚ) / (C*p + D*q : ℤ) = z) ↔
      C*p + D*q ∣ A*D - B*C :=
  (integer_quotient_iff hn).trans (denominator_dvd_det_iff hpq hCD)

/-- Write the denominators of the two operands as g*d and g*e, where g
is their gcd. Cancelling d and e leaves only the divisors of h*g to test.
A negative c covers subtraction. -/
theorem integer_div_sum_iff {a c d e g h : ℤ}
    (hd : d ≠ 0) (he : e ≠ 0) (hg : g ≠ 0)
    (ha : IsCoprime a d) (hc : IsCoprime c e) (hde : IsCoprime d e)
    (hn : a*e + d*c ≠ 0) :
    (∃ z : ℤ, (h : ℚ) / (a / ((g : ℚ)*d) + c / ((g : ℚ)*e)) = z) ↔
      a*e + d*c ∣ h*g := by
  have h₁ : IsCoprime (a*e + d*c) d := (ha.mul_left hde.symm).add_mul_left_left _
  have h₂ : IsCoprime (a*e + d*c) e :=
    (hde.mul_left hc).mul_add_right_left _
  have eq : (h : ℚ) / (a / ((g : ℚ)*d) + c / ((g : ℚ)*e)) =
      ((h*g*(d*e) : ℤ) : ℚ) / (a*e + d*c : ℤ) := by
    have d0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have e0 : (e : ℚ) ≠ 0 := by exact_mod_cast he
    have g0 : (g : ℚ) ≠ 0 := by exact_mod_cast hg
    have r0 : (a : ℚ)*e + d*c ≠ 0 := by exact_mod_cast hn
    push_cast
    rw [div_add_div _ _ (mul_ne_zero g0 d0) (mul_ne_zero g0 e0),
      show (a : ℚ)*(g*e) + g*d*c = g*(a*e + d*c) by ring]
    field_simp
  rw [eq, integer_quotient_iff hn, (h₁.mul_right h₂).dvd_mul_right_iff]

end RationalExpressions
