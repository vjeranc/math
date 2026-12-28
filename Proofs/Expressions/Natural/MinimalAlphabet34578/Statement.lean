import Math.Digits.Basis

namespace Proofs.Expressions.Natural.MinimalAlphabet34578
open ThreeFours.Quotient.Letters.Variety

/-- An alphabet preserves all ten-digit minima exactly when it contains these five. -/
def Statement : Prop :=
  ∀ S : Finset ℕ, preserves S ↔ ({3,4,5,7,8} : Finset ℕ) ⊆ S

end Proofs.Expressions.Natural.MinimalAlphabet34578
