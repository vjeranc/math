import Math.Digits.Basis

namespace Proofs.Expressions.Natural.AlphabetCoverage
open ThreeFours.Quotient.Letters.Variety

def Statement : Prop :=
  ∀ S : Finset ℕ, covers S ↔ ∃ x ∈ S, x ≤ 3

end Proofs.Expressions.Natural.AlphabetCoverage
