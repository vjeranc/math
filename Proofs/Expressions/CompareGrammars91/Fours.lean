import Proofs.Expressions.CompareGrammars91.Statement
import Proofs.Expressions.Natural.LiteralPrices91.Proof
import Math.Digits.Interpretations

namespace Proofs.Expressions.CompareGrammars91
open ThreeFours.Quotient ThreeFours.Quotient.Letters ThreeFours.Quotient.Letters.Variety

/-- Price 4 at one and 7 at four. Every four-only tree retains its cost. -/
theorem onlyFour : IsLeast (restricted {4} 91) 6 := by
  have sub : restricted {4} 91 ⊆ costs (Choice.L 1 4) id 91 := by
    apply restrict_to_prices
    intro a ha
    exact .inl ⟨Finset.mem_singleton.mp ha,rfl⟩
  have opt : IsLeast (costs (Choice.L 1 4) id 91) 6 := Choice.price91 1 4
  apply (ExpressionCost.restrict_iff sub opt).mpr
  let d := Tree.der a4
  exact ⟨.add (.mul (.mul a4 a4) a4) (.add (.add d d) d), by decide, by decide⟩

end Proofs.Expressions.CompareGrammars91
