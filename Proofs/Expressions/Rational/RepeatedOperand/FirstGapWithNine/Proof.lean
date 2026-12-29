import Proofs.Expressions.Rational.RepeatedOperand.FirstGapWithNine.Statement

set_option autoImplicit false
namespace Proofs.Expressions.Rational.RepeatedOperand.FirstGapWithNine
open RationalExpressions

theorem proof : Statement :=
  fun n _ => gap_formula 9 n

end Proofs.Expressions.Rational.RepeatedOperand.FirstGapWithNine
