import Math.Shared.NaturalExpressions.Specialize

/-! Two unit-price literals and the polynomials of cost one. -/
namespace ThreeFours.Quotient.Letters.Specialize
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {k : ℕ}

def pair (x y : ℕ) (i : Fin 2) := if i.val=0 then x else y

theorem single {P : Poly 2} (h : Form k P) (hk : k=1) (x y : ℕ) :
    eval (pair x y) P = x ∨ eval (pair x y) P = y := by
  cases h with
  | var r => rw [eval_X]; unfold pair; split <;> simp
  | add u v | mul u v => have := pos u; have := pos v; omega

end ThreeFours.Quotient.Letters.Specialize
