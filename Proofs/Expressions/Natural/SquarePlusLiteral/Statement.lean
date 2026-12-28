import Math.Digits.Parabola

set_option autoImplicit false

namespace Proofs.Expressions.Natural.SquarePlusLiteral
open ThreeFours.Quotient ThreeFours.Quotient.Letters.Specialize

/-- The target x²+y needs three literal occurrences below the derangement
threshold, except on the parabola y=x² where two suffice. -/
def Statement : Prop :=
  ∀ x y : ℕ, 4 ≤ x → 4 ≤ y → x*x+y < numDerangements (min x y) →
    IsLeast (costs (names (pair x y)) id (x*x+y)) (if y=x*x then 2 else 3)

end Proofs.Expressions.Natural.SquarePlusLiteral
