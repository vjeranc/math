import Math.RationalExpressions.Consecutive.Cutoff

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.FourInputs
open RationalExpressions.Consecutive

/-- A143190, with x the smallest of the four inputs. The values 0 through 4
are always attainable, and 5 is attainable at x = 14. Sharpness of the
cutoff 15 is equivalent to excluding 5 for all x ≥ 15. -/
def Statement : Prop := GapBounds 4 5 15

end Proofs.Expressions.Rational.ConsecutiveInputs.FourInputs
