import Math.FourCountBounds.Cover

namespace Proofs.Expressions.Real.IntervalCoverage
open ThreeFours.Tape

/-- Uniform signed intervals, the five-four seed, and selected explicit witnesses.
Each displayed cost counts fours exactly. These are sufficient budgets. -/
def Statement : Prop :=
  (∀ t : ℕ, SignedRange (4+4*t) (871 * 265^t + 6)) ∧
  SignedRange 5 1597 ∧
  (∀ t : ℕ, SignedRange (9+6*t) (114493 * 133496^t + 307128)) ∧
  (∀ t : ℕ, SignedRange (363+6*t) (2^1021 * 362880^t + 2^1007)) ∧
  Upper 4 [91,101,113,877,1597,1598] ∧
  Upper 5 [878,881,893,917,943,946,947,421621]

end Proofs.Expressions.Real.IntervalCoverage
