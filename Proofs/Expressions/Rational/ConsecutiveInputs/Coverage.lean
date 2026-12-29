import Math.RationalExpressions.Consecutive.DifferenceExpression

/-! One list of expressions suffices for all six widths. -/
set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs
open RationalExpressions.Consecutive
open RationalExpressions.Consecutive.DifferenceExpression

/-- Entry y makes y. Each d i j stands for (x+i) − (x+j). Shorter
windows reuse the initial segment of the same list. -/
private def witnesses : List DifferenceExpression := [
  -- Targets 0 through 4
  d 1 0 - d 3 2, d 1 0, d 2 0,
  d 3 0, d 2 0 + d 3 1,
  -- Targets 5 through 6
  d 2 0 + d 4 1, d 2 0 * d 4 1,
  -- Targets 7 through 12
  d 3 0 + d 5 1, d 4 0 * d 3 1, d 3 0 * d 4 1,
  d 5 0 * d 3 1, d 3 0 + d 5 1 * d 4 2, d 3 0 * d 5 1,
  -- Targets 13 through 28
  d 3 0 + d 6 1 * d 4 2, (d 3 0 + d 5 1) * d 4 2, d 5 0 * d 4 1,
  d 4 0 * d 5 1, d 4 0 * d 5 1 + d 3 2, d 3 0 * (d 4 1 + d 5 2),
  d 6 0 * d 4 1 + d 3 2, d 4 0 * (d 3 1 + d 5 2), d 3 0 * (d 4 1 + d 6 2),
  d 5 0 * d 6 2 + d 3 1, d 4 0 * d 6 1 + d 5 2, d 3 0 * d 5 1 * d 4 2,
  d 5 0 * d 6 1, d 5 0 * d 6 1 + d 3 2, d 3 0 * d 4 1 * d 5 2,
  (d 3 0 + d 5 1) * d 6 2,
  -- Targets 29 through 66
  d 7 0 * d 5 1 + d 3 2, d 3 0 * d 6 1 * d 4 2, d 5 0 * d 7 1 + d 3 2,
  d 4 0 * d 3 1 * d 6 2, (d 6 0 + d 7 2) * d 4 1, d 5 0 * d 7 1 + d 6 2,
  d 5 0 * (d 4 1 + d 6 2), d 3 0 * d 4 1 * d 6 2, d 6 0 * d 7 1 + d 3 2,
  d 6 0 * d 7 1 + d 4 2, d 6 0 * d 7 1 + d 5 2, d 5 0 * d 3 1 * d 6 2,
  d 5 0 + d 7 1 * d 4 2 * d 6 3, d 7 0 * d 3 1 * d 5 2, d 3 0 + d 5 1 * d 7 2 * d 6 4,
  (d 5 0 + d 7 1) * d 6 2, d 3 0 * d 6 1 * d 5 2, d 3 0 * d 4 1 * d 7 2 + d 6 5,
  (d 4 0 + d 6 1) * d 7 2 + d 5 3, d 3 0 * d 5 1 * d 6 2, d 7 0 * (d 4 1 + d 6 2),
  d 5 0 * d 6 1 * d 4 2, d 3 0 + d 5 1 * d 6 2 * d 7 4, d 4 0 + d 7 1 * d 6 2 * d 5 3,
  d 5 0 + d 4 1 * d 6 2 * d 7 3, d 6 0 * d 4 1 * d 5 2, d 5 0 * (d 4 1 + d 6 2 + d 7 3),
  d 7 0 * d 3 1 * d 6 2, d 3 0 * (d 5 1 * d 6 2 + d 7 4), d 4 0 + d 7 1 * d 5 2 * d 6 3,
  d 7 0 * d 5 1 * d 4 2 + d 6 3, d 4 0 * d 6 1 * d 5 2, d 6 0 * d 3 1 * d 7 2 + d 5 4,
  d 3 0 * d 5 1 * d 7 2 + d 6 4, d 7 0 * d 4 1 * d 5 2, d 4 0 * d 5 1 * d 6 2,
  d 5 0 * (d 6 1 + d 4 2 * d 7 3), d 3 0 * (d 5 1 * d 7 2 + d 6 4),
  -- Targets 67 through 133
  d 3 0 + d 5 1 * d 6 2 * d 8 4, d 4 0 + d 5 1 * d 6 2 * d 7 3, d 3 0 * (d 8 1 * d 5 2 + d 6 4),
  d 7 0 * d 6 1 * d 4 2, d 5 0 * d 8 1 * d 6 4 + d 3 2, d 3 0 * d 7 1 * d 6 2,
  d 3 0 * d 7 1 * d 6 2 + d 5 4, d 6 0 * d 7 1 * d 4 2 + d 5 3, d 3 0 * d 6 1 * d 7 2,
  d 4 0 * (d 5 1 + d 7 2 * d 6 3), d 7 0 * (d 4 1 + d 6 2 * d 5 3), d 3 0 * (d 6 1 * d 7 2 + d 5 4),
  d 4 0 + d 6 1 * d 5 2 * d 8 3, d 4 0 * d 5 1 * d 7 2, (d 4 0 * d 7 1 + d 5 2) * d 6 3,
  d 8 0 * d 6 1 * d 4 2 + d 5 3, d 4 0 * d 5 1 * d 7 2 + d 6 3, d 7 0 * d 4 1 * d 6 2,
  d 5 0 * (d 4 1 * d 6 2 + d 8 3), d 7 0 * d 4 1 * d 6 2 + d 5 3, d 3 0 * (d 8 1 * d 6 2 + d 5 4),
  d 4 0 * (d 5 1 + d 8 2 * d 6 3), d 7 0 * d 4 1 * d 6 2 + d 8 3, d 6 0 * d 4 1 * d 7 2,
  d 3 0 * d 6 1 * d 8 2 + d 5 4, d 4 0 * (d 5 1 * d 7 2 + d 6 3), d 3 0 * (d 6 1 * d 8 2 + d 5 4),
  d 4 0 + d 7 1 * d 5 2 * d 8 3, d 5 0 * (d 4 1 + d 6 2 * d 7 3), d 4 0 * d 7 1 * d 6 2,
  d 6 0 * d 5 1 * d 8 4 + d 3 2, d 7 0 * (d 4 1 + d 6 2) * d 5 3, (d 4 0 + d 8 1) * d 5 2 * d 6 3,
  d 4 0 * d 6 1 * d 7 2, d 5 0 * d 6 1 * d 8 4 + d 3 2, d 6 0 * (d 4 1 * d 7 2 + d 5 3),
  d 4 0 * d 6 1 * d 8 3 + d 5 2, d 4 0 * (d 7 1 * d 6 2 + d 5 3), d 7 0 * d 6 1 * d 5 2,
  d 7 0 * d 6 1 * d 5 2 + d 4 3, d 5 0 * d 8 1 * d 6 3 + d 4 2, d 6 0 * d 7 1 * d 5 2,
  d 6 0 * d 7 1 * d 5 2 + d 4 3, d 5 0 * (d 6 1 * d 7 3 + d 4 2), (d 6 0 * d 7 1 + d 4 3) * d 5 2,
  d 7 0 * d 5 1 * d 6 2, d 7 0 * d 5 1 * d 6 2 + d 4 3, d 6 0 * (d 7 1 * d 5 2 + d 4 3),
  d 5 0 * (d 4 1 + d 6 2 * d 8 3), (d 7 0 * d 5 1 + d 4 3) * d 6 2, (d 7 0 + d 8 2) * d 4 1 * d 6 3,
  d 4 0 * d 6 1 * d 8 2 - d 5 3, d 7 0 * (d 5 1 * d 6 2 + d 4 3), d 5 0 * d 7 1 * d 6 2,
  d 5 0 * d 7 1 * d 6 2 + d 4 3, d 4 0 * d 6 1 * d 8 2 + d 5 3, (d 8 0 * d 6 1 + d 4 3) * d 5 2,
  (d 5 0 * d 7 1 + d 4 3) * d 6 2, d 5 0 * d 6 1 * d 7 2, d 6 0 * d 4 1 * (d 5 2 + d 7 3),
  d 6 0 * d 8 1 * d 5 2 + d 4 3, d 4 0 * d 5 1 * (d 6 2 + d 7 3), d 8 0 * d 5 1 * d 6 2 + d 4 3,
  d 5 0 * (d 6 1 * d 7 2 + d 4 3), d 8 0 * d 6 2 * d 7 3 + d 4 1, d 6 0 * (d 8 1 * d 5 2 + d 4 3),
  (d 6 0 * d 5 2 + d 4 3) * d 8 1 ]

def windows : List (ℕ × ℕ) := [(4,5), (5,7), (6,13), (7,29), (8,67), (9,134)]

/-- Each of the six windows covers every target below its stated bound,
uniformly in the starting value x. -/
theorem coverage {k t : ℕ}
    (h : (k,t) ∈ windows)
    (x y : ℕ) (hy : y < t) : Hits k x y := by
  have checked : windows.all
      (fun p => check p.1 0 p.2 witnesses) = true := by decide +kernel
  exact check_sound (List.all_eq_true.mp checked (k,t) h) x (Nat.zero_le y) (by simpa using hy)

end Proofs.Expressions.Rational.ConsecutiveInputs
