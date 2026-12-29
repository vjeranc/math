import Math.RationalExpressions.Consecutive.Cutoff

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.NineInputs
open RationalExpressions.Consecutive

/-- A143193, with x the smallest of the nine inputs. The values 0 through 133
are always attainable, and 134 is attainable at x = 83746. Sharpness of the
cutoff 83747 is equivalent to excluding 134 for all x ≥ 83747. -/
def Statement : Prop := GapBounds 9 134 83747

end Proofs.Expressions.Rational.ConsecutiveInputs.NineInputs
