import Math.RationalExpressions.Counting
import Math.RationalExpressions.Spectrum

set_option autoImplicit false
namespace Proofs.Expressions.Rational.RepeatedOperand.CountIntegers
open RationalExpressions Polynomial

/-- Count distinct nonnegative integers made from n copies of n. -/
noncomputable def a258097 (n : ℕ) := {m : ℕ | Writes n n m}.ncard

/-- A258097 as a polynomial degree. The right side needs no list of
attainable numbers or expression trees. -/
def Statement : Prop :=
  ∀ n : ℕ, 0 < n → a258097 n = (gcd (spectrum n n) (integerGrid (n^n))).natDegree

end Proofs.Expressions.Rational.RepeatedOperand.CountIntegers
