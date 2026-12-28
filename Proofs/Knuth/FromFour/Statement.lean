import Math.Knuth.Integer

namespace Proofs.Knuth.FromFour

/-- Starting with a single 4 reaches every positive integer, both with
real square roots, floors and factorials (OEIS A242465) and with integer
square roots and factorials alone (OEIS A139004). -/
def Statement : Prop :=
  (∀ n : ℕ, 0 < n → OMA.S_oeis_a242465.Reachable (n : ℝ)) ∧
  (∀ n : ℕ, 0 < n → Knuth.IntegerReachable n)

end Proofs.Knuth.FromFour
