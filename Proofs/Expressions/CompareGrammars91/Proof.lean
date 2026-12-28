import Proofs.Expressions.CompareGrammars91.Digits
import Proofs.Expressions.CompareGrammars91.Fours
import Proofs.Expressions.Real.MinimumFor91.Proof

namespace Proofs.Expressions.CompareGrammars91
open ThreeFours ThreeFours.Quotient.Letters.Variety

/-- The real lower bound transfers, even before we sharpen it with literal prices. -/
theorem transferred {k : ℕ} (h : k ∈ restricted {4} 91) : 4 ≤ k :=
  ExpressionCost.lower_of_inclusion (fours_subset_real 91)
    (by simpa using ThreeFours.NinetyOne.cost) h

/-- The real four puzzle charges one for each 4 and permits free square roots. -/
theorem minimum_91_real_fours : IsLeast {k : ℕ | Writes k (91 : ℝ)} 4 :=
  ThreeFours.NinetyOne.cost

/-- Compare 91 with all digits, with the five-digit basis, with real fours,
and with natural-number fours. The respective costs are 3, 3, 4 and 6. -/
theorem proof : Statement :=
  ⟨digits91, basis91, minimum_91_real_fours, onlyFour⟩

end Proofs.Expressions.CompareGrammars91
