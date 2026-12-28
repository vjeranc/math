import Math.Shared.RealFours

namespace Proofs.NinetyOne
open ThreeFours

/-- 91 requires exactly four occurrences of 4. -/
def Statement : Prop := IsLeast {k : ℕ | Writes k (91 : ℝ)} 4

end Proofs.NinetyOne
