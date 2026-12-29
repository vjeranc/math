import Math.RationalExpressions.Consecutive.TargetPolynomial

set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.PolynomialProbes
open RationalExpressions.Consecutive Polynomial

/-- A single integer polynomial works for all defined hits of a tree.
At any such hit, simultaneous tests modulo auxiliary polynomials give
one product divisibility condition, including for nested quotients. -/
def Statement : Prop :=
  ∀ (e : Tree) (t : ℕ), ∃ H : ℤ[X], e.TargetPolynomial t H ∧
    ∀ x : ℕ, e.value x = some (t : ℚ) →
      ∀ (S : Finset ℕ) (g v w : ℕ → ℤ[X]) (M L : ℕ),
      S.Nonempty →
      (∀ i ∈ S, (g i).natDegree ≠ 0) →
      (∀ i ∈ S, (g i).eval (x : ℤ) ≠ 0) →
      (∀ i ∈ S, g i ∣ H - v i * w i) →
      (∀ i ∈ S, ((g i).resultant (v i)).natAbs ∣ M) →
      (∀ i ∈ S, (∏ j ∈ S.erase i, ((g i).resultant (g j)).natAbs) ∣ L) →
      (∏ i ∈ S, ((g i).eval (x : ℤ)).natAbs) ∣
        (M * ∏ i ∈ S, ((g i).resultant (w i)).natAbs) * L

end Proofs.Expressions.Rational.ConsecutiveInputs.PolynomialProbes
