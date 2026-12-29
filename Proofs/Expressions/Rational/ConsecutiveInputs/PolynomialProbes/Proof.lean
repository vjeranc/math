import Proofs.Expressions.Rational.ConsecutiveInputs.PolynomialProbes.Statement
import Math.RationalExpressions.Consecutive.PolynomialProbes

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.PolynomialProbes
open RationalExpressions.Consecutive

theorem proof : Statement := by
  intro e t
  obtain ⟨H,h⟩ := e.exists_targetPolynomial t
  refine ⟨H,h,?_⟩
  intro x hv S g v w M L hs hg hn hc hm hl
  exact polynomial_probes_split hs (h.root hv) hg hn hc hm hl

end Proofs.Expressions.Rational.ConsecutiveInputs.PolynomialProbes
