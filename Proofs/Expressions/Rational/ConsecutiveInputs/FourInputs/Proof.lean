import Proofs.Expressions.Rational.ConsecutiveInputs.FourInputs.Statement
import Proofs.Expressions.Rational.ConsecutiveInputs.Coverage

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.FourInputs
open RationalExpressions.Consecutive

theorem proof : Statement :=
  bounds_of_coverage (k := 4) (t := 5) (by decide) (by decide) (coverage (by decide))

end Proofs.Expressions.Rational.ConsecutiveInputs.FourInputs
