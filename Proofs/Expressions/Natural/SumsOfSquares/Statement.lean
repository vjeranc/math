import Math.Digits.Squares

set_option autoImplicit false

namespace Proofs.Expressions.Natural.SumsOfSquares
open ThreeFours.Quotient ThreeFours.Quotient.Simple

/-- Three descriptions of the reachable natural numbers with literals
4, 44 and 444, allowing any finite digit count. -/
def Statement : Prop :=
  ∀ n : ℕ, (Letters.Made Lit n ↔ InS n) ∧
    (Letters.Made Lit n ↔ Squares n) ∧
    (¬ Letters.Made Lit n ↔ n ∈ [0,1,2,3,5,6,7,10,11,14,15,19,23])

end Proofs.Expressions.Natural.SumsOfSquares
