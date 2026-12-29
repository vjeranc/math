import Proofs.Expressions.Rational.ConsecutiveInputs.Stabilization.Statement

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.Stabilization
open RationalExpressions.Consecutive

theorem proof : Statement :=
  fun k hk => ⟨firstMissing_pos hk, cutoff_isLeast k, bound_le_cutoff hk⟩

end Proofs.Expressions.Rational.ConsecutiveInputs.Stabilization
