import Proofs.Expressions.Rational.RepeatedOperand.FirstGapWithN.Statement

set_option autoImplicit false
namespace Proofs.Expressions.Rational.RepeatedOperand.FirstGapWithN
open RationalExpressions

theorem proof : Statement :=
  fun n _ => gap_formula n n

end Proofs.Expressions.Rational.RepeatedOperand.FirstGapWithN
