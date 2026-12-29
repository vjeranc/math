import Math.RationalExpressions.Consecutive.Cutoff

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.FiveInputs
open RationalExpressions.Consecutive

/-- A071110, with x the smallest of the five inputs. The values 0 through 6
are always attainable, and 7 is attainable at x = 61. Sharpness of the
cutoff 62 is equivalent to excluding 7 for all x ≥ 62. -/
def Statement : Prop := GapBounds 5 7 62

end Proofs.Expressions.Rational.ConsecutiveInputs.FiveInputs
