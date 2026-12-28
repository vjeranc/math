import Proofs.NinetyOneGrammars.Digits
import Proofs.NinetyOneGrammars.Fours
import Proofs.NinetyOne.Proof

namespace Proofs.NinetyOneGrammars
open ThreeFours ThreeFours.Quotient.Letters.Variety

/-- The real lower bound transfers, even before we sharpen it with literal prices. -/
theorem transferred {k : ℕ} (h : k ∈ restricted {4} 91) : 4 ≤ k :=
  ExpressionCost.lower_of_inclusion (fours_subset_real 91)
    (by simpa using ThreeFours.NinetyOne.cost) h

theorem proof : Statement :=
  ⟨digits91, basis91, ThreeFours.NinetyOne.cost, onlyFour⟩

end Proofs.NinetyOneGrammars
