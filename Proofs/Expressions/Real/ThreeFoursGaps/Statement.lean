import Math.Shared.RealFours

namespace Proofs.Expressions.Real.ThreeFoursGaps
open ThreeFours

/-- Arbitrarily large positive integers require more than three fours. -/
def Statement : Prop := InfinitelyManyMissing ∧ ¬Universal

end Proofs.Expressions.Real.ThreeFoursGaps
