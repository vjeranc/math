import Math.Shared.RealFours

namespace ThreeFours.Batch

/-- The least number of fours needed for a natural target in the real grammar. -/
def Minimum (n j : ℕ) : Prop := IsLeast {k : ℕ | Writes k (n:ℝ)} j

end ThreeFours.Batch
