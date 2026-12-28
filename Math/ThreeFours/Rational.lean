import Math.ThreeFours.Radicals

/-! A grammar over ℚ. Roots and powers are checked by exact equations.
A rational number used as an exponent still has to be written. -/
namespace ThreeFours

inductive QWrites : ℕ → ℚ → Prop where
  | lit {i} {q : ℚ} : Literal i (q:ℝ) → QWrites i q
  | neg {i q} : QWrites i q → QWrites i (-q)
  | sqrt {i q} : QWrites i (q^2) → 0 ≤ q → QWrites i q
  | fact {i} {n : ℕ} : QWrites i n → QWrites i n.factorial
  | der {i} {n : ℕ} : QWrites i n → QWrites i (numDerangements n)
  | add {i j a b} : QWrites i a → QWrites j b → QWrites (i+j) (a+b)
  | sub {i j a b} : QWrites i a → QWrites j b → QWrites (i+j) (a-b)
  | mul {i j a b} : QWrites i a → QWrites j b → QWrites (i+j) (a*b)
  | div {i j a b} : QWrites i a → QWrites j b → b ≠ 0 → QWrites (i+j) (a/b)
  | pow {i j a b q} : QWrites i a → QWrites j b → 0 < a → 0 ≤ q →
      q^b.den = a^b.num → QWrites (i+j) q

theorem QWrites.writes {i : ℕ} {a : ℚ} (h : QWrites i a) : Writes i (a:ℝ) := by
  induction h with
  | lit h => exact .lit h
  | neg _ ih => rw [Rat.cast_neg]; exact ih.neg
  | @sqrt i q _ hq ih =>
    rw [Rat.cast_pow] at ih
    simpa only [Real.sqrt_sq (Rat.cast_nonneg.mpr hq)] using ih.sqrt (sq_nonneg _)
  | @fact i n _ ih =>
    push_cast at ih ⊢
    exact ih.fact
  | @der i n _ ih =>
    push_cast at ih ⊢
    exact ih.der
  | add _ _ h g => rw [Rat.cast_add]; exact h.add g
  | sub _ _ h g => rw [Rat.cast_sub]; exact h.sub g
  | mul _ _ h g => rw [Rat.cast_mul]; exact h.mul g
  | div _ _ he h g => rw [Rat.cast_div]; exact h.div g (by exact_mod_cast he)
  | @pow i j a b q _ _ ha hq e h g =>
    have pos := (Rat.cast_pos (K := ℝ)).mpr ha
    have eq : (q:ℝ) = (a:ℝ)^(b:ℝ) := by
      apply (pow_left_inj₀ (Rat.cast_nonneg.mpr hq) (Real.rpow_nonneg pos.le _)
        b.den_pos.ne').mp
      rw [clear_rpow pos.le]
      exact_mod_cast e
    rw [eq]
    simpa only [abs_of_pos pos] using h.pow g (.inl pos)

end ThreeFours
