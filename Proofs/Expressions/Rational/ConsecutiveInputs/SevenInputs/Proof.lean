import Proofs.Expressions.Rational.ConsecutiveInputs.SevenInputs.Statement
import Proofs.Expressions.Rational.ConsecutiveInputs.Coverage

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.SevenInputs
open RationalExpressions.Consecutive

theorem proof : Statement :=
  bounds_of_coverage (k := 7) (t := 29) (by decide) (by decide) (coverage (by decide))

end Proofs.Expressions.Rational.ConsecutiveInputs.SevenInputs
