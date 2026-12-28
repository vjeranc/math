import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! Estimates for recovering exponents from approximations to powers of two. -/
namespace Knuth
open Real
noncomputable section

def exp₂ (t : ℝ) : ℝ := (2:ℝ)^t

theorem ep (x : ℝ) : 0 < exp₂ x := by unfold exp₂; positivity
theorem eadd (x y : ℝ) : exp₂ (x+y) = exp₂ x * exp₂ y :=
  rpow_add (by norm_num) _ _
theorem esub (x y : ℝ) : exp₂ (x-y) = exp₂ x / exp₂ y :=
  rpow_sub (by norm_num) _ _
theorem enat (k : ℕ) : exp₂ k = (2:ℝ)^k := rpow_natCast _ _
theorem econt : Continuous exp₂ := continuous_const_rpow (by norm_num)

theorem log_two_bounds : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Code.logtwo : 1/2 ≤ log 2 := log_two_bounds.1

/-- The tangent at u gives a lower bound for the change in the binary exponential. -/
theorem exp₂_tangent_le (u v : ℝ) :
    (v-u)*log 2 * exp₂ u ≤ exp₂ v - exp₂ u := by
  have hh := log_le_sub_one_of_pos (ep (v-u))
  rw [exp₂,log_rpow (by norm_num)] at hh
  have h : (v-u)*log 2 + 1 ≤ exp₂ v / exp₂ u := by
    rw [← esub,exp₂]
    linarith
  rw [le_div_iff₀ (ep _)] at h
  linarith

theorem sub_mul_exp₂_le {a b : ℝ} (hab : b ≤ a) :
    (a-b) * exp₂ b ≤ 2 * (exp₂ a - exp₂ b) := by
  have h := mul_le_mul_of_nonneg_left log_two_bounds.1 (sub_nonneg.mpr hab)
  linarith [mul_le_mul_of_nonneg_right h (ep b).le, exp₂_tangent_le b a]

theorem sub_le_twice_exp₂_sub {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    a - b ≤ 2 * (exp₂ a - exp₂ b) :=
  (le_mul_of_one_le_right (sub_nonneg.mpr hab)
    (one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hb)).trans (sub_mul_exp₂_le hab)

theorem exp₂_sub_le {u v e : ℝ} (hd : v - u ≤ e) (he : 0 ≤ e) :
    exp₂ v - exp₂ u ≤ exp₂ v * e := by
  have h := (mul_le_mul_of_nonneg_right hd (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans
    (mul_le_of_le_one_right he log_two_bounds.2)
  linarith [mul_le_mul_of_nonneg_right h (ep v).le, exp₂_tangent_le v u]

end
end Knuth
