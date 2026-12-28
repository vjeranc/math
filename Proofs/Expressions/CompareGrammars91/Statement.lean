import Math.Digits.Basis
import Math.Shared.RealFours

namespace Proofs.Expressions.CompareGrammars91
open ThreeFours ThreeFours.Quotient ThreeFours.Quotient.Letters.Variety

/-- Different alphabets and operations assign three different exact costs to 91. -/
def Statement : Prop :=
  IsLeast (costs digits id 91) 3 ∧
  IsLeast (restricted basis 91) 3 ∧
  IsLeast {k : ℕ | Writes k (91 : ℝ)} 4 ∧
  IsLeast (restricted {4} 91) 6

end Proofs.Expressions.CompareGrammars91
