import Math.Decimal.Grammar

set_option autoImplicit false

namespace Proofs.Expressions.Real.FreeDigits284
open ThreeFours.Decimal

/-- It takes exactly three freely chosen digits to make 284.
The entire progression is out of reach at cost two or less, even
with the enlarged literal set of `Expr`. -/
def Statement : Prop :=
  IsLeast {k : ℕ | ∃ s : Stock, s.card = k ∧ Uses s 284} 3 ∧
  ∀ i : ℕ, i ≤ 2 → ∀ k : ℕ, ¬ Expr i ((284 + 338954*k : ℕ) : ℝ)

end Proofs.Expressions.Real.FreeDigits284
