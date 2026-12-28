import Math.Shared.RealFours

namespace Proofs.ThreeFoursNonUniversal
open ThreeFours

/-- Arbitrarily large positive integers require more than three fours. -/
def Statement : Prop := InfinitelyManyMissing ∧ ¬Universal

end Proofs.ThreeFoursNonUniversal
