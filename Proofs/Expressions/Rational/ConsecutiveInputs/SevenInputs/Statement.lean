import Math.RationalExpressions.Consecutive.Cutoff

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.SevenInputs
open RationalExpressions.Consecutive

/-- A143191, with x the smallest of the seven inputs. The values 0 through 28
are always attainable, and 29 is attainable at x = 1853. Sharpness of the
cutoff 1854 is equivalent to excluding 29 for all x ≥ 1854. -/
def Statement : Prop := GapBounds 7 29 1854

end Proofs.Expressions.Rational.ConsecutiveInputs.SevenInputs
