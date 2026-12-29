import Math.RationalExpressions.Consecutive.Cutoff

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.Stabilization
open RationalExpressions.Consecutive

/-- For every fixed width k ≥ 4, the first gap eventually equals the first
missing constant identity. The parallel differences give a lower bound on
the least starting value from which this holds forever. -/
def Statement : Prop :=
  ∀ k ≥ 4, 0 < firstMissing k ∧ IsLeast {C | Permanent k C} (cutoff k) ∧
    lowerBound k (firstMissing k) ≤ cutoff k

end Proofs.Expressions.Rational.ConsecutiveInputs.Stabilization
