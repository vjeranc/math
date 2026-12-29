import Math.RationalExpressions.FirstGap

set_option autoImplicit false
namespace Proofs.Expressions.Rational.RepeatedOperand.FirstGapWithN
open RationalExpressions

/-- Least positive integer missing with exactly n copies of n. -/
noncomputable def a182002 (n : ℕ) := firstGap n n

def Statement : Prop :=
  ∀ n : ℕ, 0 < n → GapFormula n n (a182002 n)

end Proofs.Expressions.Rational.RepeatedOperand.FirstGapWithN
