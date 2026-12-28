import Math.Digits.Basis

namespace Proofs.DigitCoverage
open ThreeFours.Quotient.Letters.Variety

def Statement : Prop :=
  ∀ S : Finset ℕ, covers S ↔ ∃ x ∈ S, x ≤ 3

end Proofs.DigitCoverage
