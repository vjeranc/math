import Mathlib

set_option autoImplicit false

/-!
The geometric estimate used in the three-4s proof.
Write (p,r,x) for (v₁₉₉,v₅₉,log) of the inner expression and (q,s,y)
for the outer one-digit value. The scalar i absorbs powers and reciprocals.
The target has first coordinate zero, so i*p = q. We center r/p at 4
since one digit satisfies p ≤ r ≤ 7*p. The error e is zero for exact
powers, products and quotients. A repeated summand costs at most log 2.
-/
namespace ThreeFours.Geometry

variable {p q r s x y i c e : ℝ}

/-- Projection along the target eliminates the common scale. -/
theorem project (cancel : i*p = q) (pos : 0 < q) :
    q * (x/p - y/q) = i*x - y := by
  have hp := right_ne_zero_of_mul (cancel.trans_ne pos.ne')
  rw [mul_sub,mul_div_cancel₀ _ pos.ne',← cancel,mul_assoc,mul_div_cancel₀ _ hp]

/-- The target (0, i*r-s, i*x-y) maps to zero when its slope is a.
The two inputs then have identical normalized projected coordinates. -/
theorem direction (cancel : i*p = q) (pos : 0 < q) {a : ℝ}
    (target : i*x-y = a*(i*r-s)) :
    (x-a*r)/p = (y-a*s)/q := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ pos.ne'
  rw [project cancel pos,mul_zero]
  linear_combination target

/-- The same argument bounds both the valuation and logarithmic differences. -/
theorem bound (cancel : i*p = q) (hq : 0 ≤ q)
    (inner : |r - 4*p| ≤ c*|p|) (outer : |s - 4*q| ≤ 3*q)
    (ne : i*r ≠ s) (cost : |i*x-y| ≤ 7*|i*r-s| + e) :
    0 < q ∧ |i*r-s| ≤ (c+3)*q ∧
    q * |x/p - y/q| = |i*x-y| ∧ |i*x-y| ≤ 7*(c+3)*q + e := by
  have a : |i*(r-4*p)| ≤ c*q := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left inner (abs_nonneg i)).trans_eq (by
      rw [mul_left_comm,← abs_mul,cancel,abs_of_nonneg hq])
  have b : |i*r-s| ≤ (c+3)*q := by
    rw [show i*r-s = i*(r-4*p)-(s-4*q) by rw [← cancel]; ring,add_mul]
    exact (abs_sub _ _).trans (add_le_add a outer)
  have pos : 0 < q := hq.lt_of_ne (by
    rintro h
    rw [← h,mul_zero] at b
    exact (abs_pos.mpr (sub_ne_zero.mpr ne)).not_ge b)
  refine ⟨pos, b, ?_, by linarith⟩
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos, project cancel pos]

end ThreeFours.Geometry
