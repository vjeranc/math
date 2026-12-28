import Math.Digits.LiteralPrices

set_option autoImplicit false

namespace ThreeFours.Quotient.Letters.Choice

/-- Prices of the four candidate inventories for 91. -/
def best (p q : ℕ) := min (min (6*p) (2*p+q)) (min (p+4*q) (8*q))

end ThreeFours.Quotient.Letters.Choice

namespace Proofs.Expressions.Natural.LiteralPrices91
open ThreeFours.Quotient ThreeFours.Quotient.Letters.Choice

/-- The same four inventories suffice for all nonnegative integer prices. -/
def Statement : Prop := ∀ p q : ℕ, IsLeast (costs (L p q) id 91) (best p q)

end Proofs.Expressions.Natural.LiteralPrices91
