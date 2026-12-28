import Math.Knuth.Starts

namespace Proofs.Knuth.UniversalStarts

/-- The starting values that reach every positive integer by factorial
and integer square root are precisely the natural numbers at least 3. -/
def Statement : Prop :=
  ∀ a : ℕ, (∀ n : ℕ, 0 < n → Relation.ReflTransGen OMA.S_oeis_a139003.Step a n) ↔ 3 ≤ a

end Proofs.Knuth.UniversalStarts
