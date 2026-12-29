import Math.RationalExpressions.Elimination
import Math.RationalExpressions.Grammar

/-! A polynomial recurrence for the rational values at an exact leaf count. -/
set_option autoImplicit false
namespace RationalExpressions
open Polynomial
noncomputable section

private def resultVar : ℚ[X][X][X] := C (C X)
private def leftVar : ℚ[X][X][X] := C X
private def rightVar : ℚ[X][X][X] := X

/-- All four root operations. Factor order follows the order of the grammar. -/
def combine (p q : ℚ[X]) : ℚ[X] :=
  pair p q (resultVar - (leftVar + rightVar)) *
  (pair p q (resultVar - (leftVar - rightVar)) *
  (pair p q (resultVar - leftVar * rightVar) *
   pair p (withoutZero q) (rightVar * resultVar - leftVar)))

theorem Encodes.combine {p q : ℚ[X]} {A B : ℚ → Prop} (hp : Encodes p A) (hq : Encodes q B) :
    Encodes (RationalExpressions.combine p q)
      (fun t => ∃ x y, A x ∧ B y ∧ Operation x y t) := by
  have add := hp.pair hq (g := resultVar - (leftVar + rightVar))
    (F := fun x y t => t = x+y) (by
      intro x y _ _
      simpa [resultVar, leftVar, rightVar] using point (x+y))
  have sub := hp.pair hq (g := resultVar - (leftVar - rightVar))
    (F := fun x y t => t = x-y) (by
      intro x y _ _
      simpa [resultVar, leftVar, rightVar] using point (x-y))
  have mul := hp.pair hq (g := resultVar - leftVar * rightVar)
    (F := fun x y t => t = x*y) (by
      intro x y _ _
      simpa [resultVar, leftVar, rightVar, mul_comm (C y : ℚ[X]) (C x)] using point (x*y))
  have div := hp.pair hq.withoutZero (g := rightVar * resultVar - leftVar)
    (F := fun x y t => t = x/y) (by
      intro x y _ hy
      have eq : C y * X - C x = C y * (X - C (x/y)) := by
        rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hy.2]
      simpa [resultVar, leftVar, rightVar, eq] using (point (x/y)).scale hy.2)
  apply (add.mul (sub.mul (mul.mul div))).congr
  intro t
  simp only [Operation, and_or_left, exists_or, and_assoc]

/-- At fixed operand b, this recurrence uses only arithmetic on polynomial
coefficients. The zero-leaf layer is empty, represented by 1. -/
def spectrum (b : ℕ) : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X - C (b : ℚ)
  | k+2 => UniqueFactorizationMonoid.radical
      (∏ i : Fin (k+1), combine (spectrum b (i.val+1)) (spectrum b (k-i.val+1)))
termination_by m => m
decreasing_by all_goals omega

theorem spectrum_spec (b k : ℕ) : Encodes (spectrum b k) (Writes b k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      rw [spectrum]
      exact ⟨one_ne_zero, .one, fun t => iff_of_false (by simp) (fun h => by
        have := Writes.positive h
        omega)⟩
    | 1 =>
      rw [spectrum]
      exact (point _).congr fun t => writes_one.symm
    | k+2 =>
      rw [spectrum]
      let f := fun i : Fin (k+1) => combine (spectrum b (i.val+1)) (spectrum b (k-i.val+1))
      have h (i : Fin (k+1)) : Encodes (f i) (fun t => ∃ x y,
          Writes b (i.val+1) x ∧ Writes b (k-i.val+1) y ∧ Operation x y t) :=
        (ih (i.val+1) (by omega)).combine (ih (k-i.val+1) (by omega))
      apply Encodes.reduce
      refine ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (h i).ne),
        Splits.prod fun i _ => (h i).splits, ?_⟩
      intro t
      change eval t (∏ i, f i) = 0 ↔ _
      simp only [eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
        fun i => (h i).test t, writes_split]

end
end RationalExpressions
