import Math.RationalExpressions.FirstGap

set_option autoImplicit false
namespace Proofs.Expressions.Rational.RepeatedOperand.FirstGapWithNine
open RationalExpressions

/-- Least positive integer missing with exactly n copies of 9. -/
noncomputable def a066409 (n : ℕ) := firstGap 9 n

def Statement : Prop :=
  ∀ n : ℕ, 0 < n → GapFormula 9 n (a066409 n)

end Proofs.Expressions.Rational.RepeatedOperand.FirstGapWithNine
