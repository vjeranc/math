import Math.ThreeFours.Dilation
import Math.ThreeFours.NormalForms

/-! Recover written expressions from the exact rational projection. -/
namespace ThreeFours.NormalForms
open QDomain
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {x : ℝ} {q : ℚ} {k : ℕ}

theorem Inner.writes (g : Inner q) : Writes 2 (q:ℝ) := by
  cases g with
  | lit t => exact .lit t
  | fact _ w => rw [Rat.cast_natCast]; exact w.fact
  | der _ w => rw [Rat.cast_natCast]; exact w.der
  | sum u v => rw [Rat.cast_add]; exact u.real.add v.real
  | mul u v => rw [Rat.cast_mul]; exact u.real.mul v.real
  | div u v e => rw [Rat.cast_div]; exact u.real.div v.real (by exact_mod_cast e)
  | @pow a b _ u v ha hc e =>
    have pos := (Rat.cast_pos (K := ℝ)).mpr ha
    have eq : (q:ℝ) = (a:ℝ)^(b:ℝ) := by
      apply (pow_left_inj₀ (Rat.cast_nonneg.mpr hc) (Real.rpow_nonneg pos.le _)
        b.den_pos.ne').mp
      rw [clear_rpow pos.le]
      exact_mod_cast e
    rw [eq]
    simpa only [abs_of_pos pos] using u.real.pow v.real (.inl pos)

theorem descend {i : ℕ} (h : Writes i (x^(2^k:ℕ))) (hx : 0 ≤ x) : Writes i x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,pow_mul] at h
    apply ih
    simpa only [Real.sqrt_sq (pow_nonneg hx (2^k:ℕ))] using h.sqrt (sq_nonneg _)

end ThreeFours.NormalForms
