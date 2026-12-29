import Proofs.Expressions.Rational.RepeatedOperand.CountIntegers.Statement

set_option autoImplicit false
namespace Proofs.Expressions.Rational.RepeatedOperand.CountIntegers
open RationalExpressions

theorem proof : Statement := by
  intro n hn
  apply (spectrum_spec n n).count_naturals
  intro m hm
  by_cases h : n = 1
  · subst n
    have e : m = 1 := Nat.cast_injective (writes_one.mp hm : (m : ℚ) = (↑(1 : ℕ) : ℚ))
    simp [e]
  exact Writes.bound hm le_rfl (by omega)

end Proofs.Expressions.Rational.RepeatedOperand.CountIntegers
