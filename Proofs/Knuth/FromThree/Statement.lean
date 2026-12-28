import Math.Knuth.Starts

namespace Proofs.Knuth.FromThree

/-- Starting with 3, factorial and integer square root reach every
positive integer (OEIS A139003, statement by Sudharsan Rajendiran). -/
def Statement : Prop :=
  ∀ n : ℕ, 0 < n → Relation.ReflTransGen OMA.S_oeis_a139003.Step 3 n

end Proofs.Knuth.FromThree
