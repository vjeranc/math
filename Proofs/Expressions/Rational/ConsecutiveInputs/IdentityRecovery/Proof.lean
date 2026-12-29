import Math.RationalExpressions.Consecutive.Recovery
import Proofs.Expressions.Rational.ConsecutiveInputs.IdentityRecovery.Statement

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.IdentityRecovery
open RationalExpressions.Consecutive

theorem proof : Statement := by
  intro k hk
  exact ⟨fun _ hx _ _ he hi => hi.using_subset hk hx he,
    fun _ hx _ ht => hits_below_firstMissing hk hx ht, cutoff_eq_iff_no_late_hit hk⟩

end Proofs.Expressions.Rational.ConsecutiveInputs.IdentityRecovery
