import Math.RationalExpressions.Consecutive.OneInput

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.MatchedInputs
open RationalExpressions.Consecutive

/-- Among trees with a single varying input and matched constant blocks,
the parallel differences attain the last possible start for every missing
identity. For the full grammar only unmatched hits remain. -/
def Statement : Prop :=
  ∀ k ≥ 4,
    (∀ t, ¬ Constant k t →
      IsGreatest {x : ℕ | ∃ e : Tree, e.allowed k ∧ e.Matched k ∧
        e.value x = some (t : ℚ)} (lowerBound k t - 1)) ∧
    (let t := firstMissing k
     let C := lowerBound k t
     cutoff k = C ↔
       (∀ x ≥ C, ∀ e : Tree, e.allowed k → ¬ e.Matched k → e.value x ≠ some (t : ℚ)))

end Proofs.Expressions.Rational.ConsecutiveInputs.MatchedInputs
