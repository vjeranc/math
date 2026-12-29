import Proofs.Expressions.Rational.ConsecutiveInputs.NineInputs.Statement
import Proofs.Expressions.Rational.ConsecutiveInputs.Coverage

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.NineInputs
open RationalExpressions.Consecutive

theorem proof : Statement :=
  bounds_of_coverage (k := 9) (t := 134) (by decide) (by decide) (coverage (by decide))

end Proofs.Expressions.Rational.ConsecutiveInputs.NineInputs
