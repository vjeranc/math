import Math.Digits.Basis

namespace Proofs.FiveDigits8567
open ThreeFours.Quotient ThreeFours.Quotient.Letters.Variety

/-- Every shortest expression for 8567 uses five distinct digits. -/
def Statement : Prop :=
  IsLeast (costs digits id 8567) 5 ∧
  ∀ e : Tree digits 5, run id e = 8567 → (used e).card = 5

end Proofs.FiveDigits8567
