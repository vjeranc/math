import Proofs.Expressions.Rational.ConsecutiveInputs.EightInputs.Statement
import Proofs.Expressions.Rational.ConsecutiveInputs.Coverage

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.EightInputs
open RationalExpressions.Consecutive

theorem proof : Statement :=
  bounds_of_coverage (k := 8) (t := 67) (by decide) (by decide) (coverage (by decide))

end Proofs.Expressions.Rational.ConsecutiveInputs.EightInputs
