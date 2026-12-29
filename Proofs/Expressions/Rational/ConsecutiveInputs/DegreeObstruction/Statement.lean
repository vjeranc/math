import Math.RationalExpressions.Consecutive.RawFraction

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction
open RationalExpressions.Consecutive

/-- At each sufficiently large dilation there is a twelve-label expression
whose numerator loses seven degrees. Every alternative on at most twelve
labels from this window agreeing infinitely often loses at least as many. -/
def Statement : Prop :=
  ∀ h : ℕ, 10^12 ≤ h → ∃ f : Tree,
    f.allowed (38*h+1) ∧ f.labels.length = 12 ∧
    (∀ x, ∃ v, f.value x = some v) ∧ f.raw.a = 7 ∧ f.raw.num.natDegree = 0 ∧
    ∀ e : Tree, e.allowed (38*h+1) → e.labels.length ≤ 12 →
      {x : ℕ | ∃ v, e.value x = some v ∧ f.value x = some v}.Infinite →
      e.raw.num.natDegree + 7 ≤ e.raw.a

end Proofs.Expressions.Rational.ConsecutiveInputs.DegreeObstruction
