import Math.ThreeTest.ThreeForms

set_option autoImplicit false

namespace Proofs.ThreeFoursReduction
open ThreeFours

/-- Exact rational membership with two fours, a normal form for positive
three-four targets, and a strictly decreasing unary step above 100. -/
def Statement : Prop :=
  (∀ q : ℚ, ThreeTest.Projection q ↔ Writes 2 (q : ℝ)) ∧
  (∀ n : ℕ, 0 < n → (Writes 3 (n : ℝ) ↔ ThreeTest.Form n)) ∧
  (∀ n : ℕ, 100 < n →
    (Writes 3 (n : ℝ) ↔ n = 444 ∨ ThreeTest.Binary n ∨
      ∃ m : Fin n, ThreeTest.Pred m.val n ∧ Writes 3 (m.val : ℝ)))

end Proofs.ThreeFoursReduction
