import Math.RationalExpressions.Consecutive.RawFraction

/-! Legal evaluations determine the rational function of the raw pair.
The converse can fail because the raw denominator omits some guards. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive
open Polynomial

/-- A defined value satisfies the raw fraction equation with nonzero denominator. -/
theorem Tree.raw_eval_of_value {e : Tree} {x : ℕ} {v : ℚ} (h : e.value x = some v) :
    e.raw.den.eval (x : ℚ) ≠ 0 ∧ e.raw.num.eval (x : ℚ) = v * e.raw.den.eval (x : ℚ) := by
  induction e generalizing v with
  | lit i => simp [value] at h; simp [raw, h]
  | bin op a b ih jh =>
    rw [value] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ha, hna⟩ := ih hu
    obtain ⟨hb, hnb⟩ := jh hw
    cases op with
    | add | sub | mul =>
      simp [Op.apply] at h
      simp [raw, RawFraction.combine, ha, hb, hna, hnb, ← h]
      ring
    | div =>
      by_cases hz : w = 0
      · simp [Op.apply, hz] at h
      simp [Op.apply, hz] at h
      simp [raw, RawFraction.combine, ha, hb, hna, hnb, hz, ← h]
      field_simp

/-- Agreement at infinitely many defined starts gives equality after clearing
the raw denominators, both of which are nonzero polynomials. -/
theorem Tree.raw_eq_of_infinite {a b : Tree}
    (h : {x : ℕ | ∃ v, a.value x = some v ∧ b.value x = some v}.Infinite) :
    a.raw.num * b.raw.den = b.raw.num * a.raw.den ∧ a.raw.den ≠ 0 ∧ b.raw.den ≠ 0 := by
  obtain ⟨x, v, ha, hb⟩ := h.nonempty
  refine ⟨?_, fun hz => (raw_eval_of_value ha).1 (by simp [hz]),
    fun hz => (raw_eval_of_value hb).1 (by simp [hz])⟩
  apply sub_eq_zero.mp
  by_contra hn
  have finite : {y : ℕ | (a.raw.num * b.raw.den - b.raw.num * a.raw.den).IsRoot (y : ℚ)}.Finite :=
    (finite_setOfPred_isRoot hn).preimage (Nat.cast_injective.injOn)
  apply h
  apply finite.subset
  rintro y ⟨w, hw, hw'⟩
  simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_mul,
    (raw_eval_of_value hw).2, (raw_eval_of_value hw').2]
  ring

end RationalExpressions.Consecutive
