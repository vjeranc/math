import Math.RationalExpressions.Consecutive.Cutoff

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.SixInputs
open RationalExpressions.Consecutive

/-- A060316, with x the smallest of the six inputs. The values 0 through 12
are always attainable, and 13 is attainable at x = 206. Sharpness of the
cutoff 207 is equivalent to excluding 13 for all x ≥ 207. -/
def Statement : Prop := GapBounds 6 13 207

end Proofs.Expressions.Rational.ConsecutiveInputs.SixInputs
