import Mathlib

/-!
# Integer coordinates along powers of a target

A weight additive on positive products and equal to one at n splits off
the integer powers of n. The other coordinate is a positive rational.
In particular, this line of rationals is closed under extracting roots
whenever the result is rational.
-/
namespace ThreeFours.QDomain
set_option autoImplicit false

def Hit (n : ℕ) (x : ℚ) : Prop := ∃ k : ℤ, k ≠ 0 ∧ |x| = (n:ℚ)^k

structure TargetScale (n : ℕ) where
  large : 1 < n
  w : ℚ → ℤ
  mul : ∀ {x y : ℚ}, 0 < x → 0 < y → w (x*y) = w x + w y
  pow : ∀ (x : ℚ) (m : ℤ), w (x^m) = m * w x
  unit : w n = 1

namespace TargetScale
variable {n : ℕ} (s : TargetScale n) {x y z : ℚ}
include s

theorem positive : (0:ℚ) < n := by exact_mod_cast zero_lt_one.trans s.large

/-- If a nonzero power of the target is also an integer power of x, its
exponent determines that of x. This includes negative exponents. -/
theorem hit_of_power (hx : 0 < x) {a k : ℤ} (hk : k ≠ 0)
    (e : x^a = (n:ℚ)^k) : Hit n x := by
  have hw := congrArg s.w e
  rw [s.pow,s.pow,s.unit,mul_one] at hw
  have nz := hw.trans_ne hk
  refine ⟨s.w x,right_ne_zero_of_mul nz,?_⟩
  rw [abs_of_pos hx]
  apply (zpow_left_inj₀ hx.le (zpow_pos s.positive _).le (left_ne_zero_of_mul nz)).mp
  rw [← zpow_mul,mul_comm (s.w x),hw,e]

theorem base (h : Hit n z) (hx : 0 < x) (hz : 0 ≤ z)
    (e : z^y.den = x^y.num) : Hit n x := by
  obtain ⟨k,hk,hz'⟩ := h
  rw [abs_of_nonneg hz] at hz'
  apply s.hit_of_power hx (a:=y.num) (mul_ne_zero hk (by exact_mod_cast y.den_pos.ne' : (y.den:ℤ) ≠ 0))
  rw [zpow_mul,← hz',zpow_natCast,e]

/-- Remove the integer power of the target. -/
def rep (x : ℚ) : ℚ := x / (n:ℚ) ^ s.w x

theorem recover (x : ℚ) : s.rep x * (n:ℚ) ^ s.w x = x :=
  div_mul_cancel₀ _ (zpow_ne_zero _ s.positive.ne')

theorem rep_pos (hx : 0 < x) : 0 < s.rep x :=
  div_pos hx (zpow_pos s.positive _)

theorem rep_mul (hx : 0 < x) (hy : 0 < y) : s.rep (x*y) = s.rep x * s.rep y := by
  simp only [rep,s.mul hx hy,zpow_add₀ s.positive.ne',div_mul_div_comm]

theorem shift (hx : 0 < x) (k : ℤ) : s.rep (x*(n:ℚ)^k) = s.rep x := by
  rw [s.rep_mul hx (zpow_pos s.positive k),show s.rep ((n:ℚ)^k) = 1 by
    rw [rep,s.pow,s.unit,mul_one,div_self (zpow_ne_zero _ s.positive.ne')],mul_one]

/-- When the transverse coordinates agree, the weights recover the unique shift. -/
theorem equal_iff (hy : 0 < y) :
    s.rep x = s.rep y ↔ x = y * (n:ℚ) ^ (s.w x - s.w y) := by
  constructor
  · intro h
    calc
      x = s.rep y * (n:ℚ) ^ s.w x := by rw [← h,s.recover]
      _ = y * (n:ℚ) ^ (s.w x - s.w y) := by
        rw [rep,zpow_sub₀ s.positive.ne',div_mul_eq_mul_div,mul_div_assoc]
  · intro h
    exact (congrArg s.rep h).trans (s.shift hy _)

theorem orbit_iff (hy : 0 < y) :
    s.rep x = s.rep y ↔ ∃ k : ℤ, x = y * (n:ℚ)^k := by
  refine ⟨fun h => ⟨_,(s.equal_iff hy).mp h⟩, ?_⟩
  rintro ⟨k,rfl⟩
  exact s.shift hy k

end TargetScale
end ThreeFours.QDomain
