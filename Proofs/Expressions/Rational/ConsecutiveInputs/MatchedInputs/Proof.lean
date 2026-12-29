import Math.RationalExpressions.Consecutive.Recovery
import Proofs.Expressions.Rational.ConsecutiveInputs.MatchedInputs.Statement
import Proofs.Expressions.Rational.ConsecutiveInputs.MatchedInputs.Cancellation

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.MatchedInputs
open RationalExpressions.Consecutive

theorem proof : Statement := by
  intro k hk
  refine ⟨fun _ ht => last_matched_hit hk ht, ?_⟩
  dsimp only
  rw [cutoff_eq_iff_no_late_hit hk]
  constructor
  · exact fun h x hx e he _ hv => h x hx ⟨e,he,hv⟩
  · rintro h x hx ⟨e,he,hv⟩
    exact h x hx e he (fun hm =>
      (hm.lt_lowerBound hk (firstMissing_isLeast k).1 he hv).not_ge hx) hv

end Proofs.Expressions.Rational.ConsecutiveInputs.MatchedInputs
