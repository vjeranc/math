import Math.RationalExpressions.Consecutive.RawFraction

/-! Four fractions on twelve disjoint labels. After dilation by h the
ordinary numerator degree is seven, but all terms involving X cancel. -/
set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction.Dilation
open RationalExpressions.Consecutive
open Polynomial

private def term (h u v w : ℕ) : Tree :=
  .bin .div (.lit (u * h)) (.bin .mul (.lit (v * h)) (.lit (w * h)))

/-- The two differences pair opposite poles around the input X + 19h. -/
def exampleTree (h : ℕ) : Tree :=
  .bin .add
    (.bin .sub (term h 0 20 12) (term h 38 18 26))
    (.bin .sub (term h 35 14 27) (term h 3 24 11))

theorem exampleTree_labels (h : ℕ) :
    (exampleTree h).labels =
      [0,20,12,38,18,26,35,14,27,3,24,11].map (· * h) := rfl

theorem exampleTree_length (h : ℕ) : (exampleTree h).labels.length = 12 := rfl

theorem exampleTree_nodup {h : ℕ} (hh : 0 < h) : (exampleTree h).labels.Nodup := by
  rw [exampleTree_labels]
  apply List.Nodup.map (fun _ _ => Nat.eq_of_mul_eq_mul_right hh)
  decide

theorem exampleTree_bound {h i : ℕ} (hi : i ∈ (exampleTree h).labels) : i ≤ 38 * h := by
  rw [exampleTree_labels, List.mem_map] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  apply Nat.mul_le_mul_right
  simp at hj
  omega

theorem exampleTree_allowed {h : ℕ} (hh : 0 < h) :
    (exampleTree h).allowed (38 * h + 1) :=
  ⟨exampleTree_nodup hh, fun _ hi => Nat.lt_succ_of_le (exampleTree_bound hi)⟩

theorem exampleTree_a (h : ℕ) : (exampleTree h).raw.a = 7 := rfl

theorem exampleTree_b (h : ℕ) : (exampleTree h).raw.b = 8 := rfl

theorem exampleTree_den_monic (h : ℕ) : (exampleTree h).raw.den.Monic := by
  simp only [exampleTree, term, Tree.raw, RawFraction.combine, one_mul, mul_one]
  repeat' first | apply Monic.mul | apply monic_X_add_C

theorem exampleTree_num (h : ℕ) :
    (exampleTree h).raw.num = C (362880 * (h : ℚ)^7) := by
  simp only [exampleTree, term, Tree.raw, RawFraction.combine, one_mul, mul_one,
    Nat.cast_mul, map_mul, map_natCast, map_ofNat, map_pow]
  ring

theorem exampleTree_den_pos {h : ℕ} (hh : 0 < h) (x : ℕ) :
    0 < (exampleTree h).raw.den.eval (x : ℚ) := by
  simp only [exampleTree, term, Tree.raw, RawFraction.combine, one_mul, mul_one,
    eval_mul, eval_add, eval_X, eval_C]
  positivity

/-- Each divisor is a product of positive inputs, so there are no holes
at any natural start, including zero. -/
theorem exampleTree_value {h : ℕ} (hh : 0 < h) (x : ℕ) :
    (exampleTree h).value x =
      some (362880 * (h : ℚ)^7 / (exampleTree h).raw.den.eval (x : ℚ)) := by
  have hf : (exampleTree h).fraction =
      ⟨(exampleTree h).raw.num, (exampleTree h).raw.den⟩ := by
    simp [exampleTree, term, Tree.fraction, Fraction.combine, Tree.raw, RawFraction.combine]
  rw [← Tree.fraction_spec, hf, Fraction.atInput]
  simp only [ite_eq_right (exampleTree_den_pos hh x).ne', exampleTree_num, eval_C]

end Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction.Dilation
