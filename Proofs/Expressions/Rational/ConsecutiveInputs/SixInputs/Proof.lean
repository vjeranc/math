import Proofs.Expressions.Rational.ConsecutiveInputs.SixInputs.Statement
import Proofs.Expressions.Rational.ConsecutiveInputs.Coverage

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.SixInputs
open RationalExpressions.Consecutive

theorem proof : Statement :=
  bounds_of_coverage (k := 6) (t := 13) (by decide) (by decide) (coverage (by decide))

end Proofs.Expressions.Rational.ConsecutiveInputs.SixInputs
