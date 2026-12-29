import Math.RationalExpressions.Consecutive.Replacement
import Math.RationalExpressions.Consecutive.DegreeLoss
import Math.RationalExpressions.Consecutive.RawEvaluation
import Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction.Dilation

/-! Any tree agreeing with the example at infinitely many starts loses at
least seven numerator degrees, even with arbitrary new labels from the
same window, provided it uses at most twelve of them. -/
set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction.Dilation
open RationalExpressions.Consecutive
open Polynomial

theorem unavoidable_loss {h : ℕ} (hh : 10^12 ≤ h) {e : Tree}
    (hn : e.labels.length ≤ 12) (hb : ∀ i ∈ e.labels, i ≤ 38*h)
    (he : {x : ℕ | ∃ v, e.value x = some v ∧ (exampleTree h).value x = some v}.Infinite) :
    e.raw.num.natDegree + 7 ≤ e.raw.a := by
  obtain ⟨eq,hd,_⟩ := Tree.raw_eq_of_infinite he
  rw [exampleTree_num] at eq
  have hp : 0 < h := by omega
  have hB : 0 < 38*h := by omega
  have hc := Tree.constant_numerator_bound (A := 362880*h^7) hB hb hd
    (exampleTree_den_monic h) (by push_cast; exact eq)
  by_contra! hsmall
  have hle : e.raw.a ≤ 6 + e.raw.num.natDegree := by omega
  have hu := hc.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 4) hn)
    (Nat.pow_le_pow_right hB hle))
  rw [pow_add,← mul_assoc] at hu
  have hv := Nat.le_of_mul_le_mul_right hu (pow_pos hB _)
  rw [mul_pow,show h^7 = h * h^6 by ring,← mul_assoc,← mul_assoc] at hv
  have := Nat.le_of_mul_le_mul_right hv (pow_pos hp _)
  omega

/-- In particular, even an exact replacement on a subset of the original
labels cannot satisfy the polynomial bound 2a ≤ n+p. -/
theorem no_replacement {h : ℕ} (hh : 10^12 ≤ h) {e : Tree}
    (hr : e.Replaces (exampleTree h)) :
    e.labels.length + e.raw.num.natDegree < 2 * e.raw.a := by
  have hp : 0 < h := by omega
  have hn := hr.nodup (exampleTree_nodup hp)
  have hl : e.labels.length ≤ 12 := by
    rw [← exampleTree_length h, ← List.toFinset_card_of_nodup hn,
      ← List.toFinset_card_of_nodup (exampleTree_nodup hp)]
    exact Finset.card_le_card (fun _ hi => List.mem_toFinset.mpr (hr.subset (List.mem_toFinset.mp hi)))
  have he : {x : ℕ | ∃ v, e.value x = some v ∧ (exampleTree h).value x = some v}.Infinite := by
    apply Set.infinite_univ.mono
    intro x _
    exact ⟨_,(hr.same x).trans (exampleTree_value hp x),exampleTree_value hp x⟩
  have := unavoidable_loss hh hl (fun _ hi => exampleTree_bound (hr.subset hi)) he
  omega

end Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction.Dilation
