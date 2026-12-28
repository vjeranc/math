import Math.Shared.RealFours

namespace Proofs.Expressions.Real.MinimumFor91
open ThreeFours

/-- 91 requires exactly four occurrences of 4. -/
def Statement : Prop := IsLeast {k : ℕ | Writes k (91 : ℝ)} 4

end Proofs.Expressions.Real.MinimumFor91
