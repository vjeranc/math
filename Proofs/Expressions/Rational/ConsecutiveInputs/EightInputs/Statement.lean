import Math.RationalExpressions.Consecutive.Cutoff

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.EightInputs
open RationalExpressions.Consecutive

/-- A143192, with x the smallest of the eight inputs. The values 0 through 66
are always attainable, and 67 is attainable at x = 8372. Sharpness of the
cutoff 8373 is equivalent to excluding 67 for all x ≥ 8373. -/
def Statement : Prop := GapBounds 8 67 8373

end Proofs.Expressions.Rational.ConsecutiveInputs.EightInputs
