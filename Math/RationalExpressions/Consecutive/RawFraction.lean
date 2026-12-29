import Math.RationalExpressions.Consecutive.Stabilization

/-! Unguarded numerator and denominator, together with the degrees before
specializing labels. Unlike the fraction used for partial evaluation, a
quotient introduces no extra denominator factors in these polynomials. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive
open Polynomial
noncomputable section

structure RawFraction where
  num : ℚ[X]
  den : ℚ[X]
  a : ℕ
  b : ℕ

def RawFraction.combine (l r : RawFraction) : Op → RawFraction
  | .add => ⟨l.num*r.den + r.num*l.den, l.den*r.den, max (l.a+r.b) (r.a+l.b), l.b+r.b⟩
  | .sub => ⟨l.num*r.den - r.num*l.den, l.den*r.den, max (l.a+r.b) (r.a+l.b), l.b+r.b⟩
  | .mul => ⟨l.num*r.num, l.den*r.den, l.a+r.a, l.b+r.b⟩
  | .div => ⟨l.num*r.den, l.den*r.num, l.a+r.b, l.b+r.a⟩

/-- Raw polynomials for a degree argument. Disjoint child labels imply that
the two cross terms have disjoint monomial supports before specialization. -/
def Tree.raw : Tree → RawFraction
  | .lit i => ⟨X + C (i : ℚ), 1, 1, 0⟩
  | .bin op a b => a.raw.combine b.raw op

end
end RationalExpressions.Consecutive
