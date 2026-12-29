import Math.RationalExpressions.Consecutive.Cutoff
import Math.RationalExpressions.Consecutive.Magnitude

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.IdentityRecovery
open RationalExpressions.Consecutive

/-- Beyond a uniform threshold, each identity can be recovered on a subset
of its labels. Only the first missing identity can delay the cutoff. -/
def Statement : Prop :=
  ∀ k ≥ 4,
    (∀ x : ℕ, (k-(k-1)/2)^(k/2) < x + (k-1)/2 →
      ∀ (e : Tree) (t : ℕ), e.allowed k → e.identity t → Tree.Using e.labels x (t : ℚ)) ∧
    (∀ x ≥ lowerBound k (firstMissing k), ∀ t < firstMissing k, Hits k x t) ∧
    (cutoff k = lowerBound k (firstMissing k) ↔
      ∀ x ≥ lowerBound k (firstMissing k), ¬ Hits k x (firstMissing k))

end Proofs.Expressions.Rational.ConsecutiveInputs.IdentityRecovery
