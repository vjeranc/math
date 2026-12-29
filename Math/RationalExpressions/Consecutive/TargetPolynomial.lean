import Math.RationalExpressions.Consecutive.RawEvaluation

/-! Any defined hit, at any nesting depth, gives a root of an integer
polynomial. Clearing the fractions only gives a necessary condition. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive.Tree
open Polynomial

def TargetPolynomial (e : Tree) (t : ℕ) (H : ℤ[X]) : Prop :=
  H.map (Int.castRingHom ℚ) = e.raw.num - C (t : ℚ) * e.raw.den

private theorem raw_integral (e : Tree) :
    ∃ P Q : ℤ[X], P.map (Int.castRingHom ℚ) = e.raw.num ∧
                   Q.map (Int.castRingHom ℚ) = e.raw.den := by
  induction e with
  | lit i => exact ⟨X + C (i : ℤ),1,by simp [raw],by simp [raw]⟩
  | bin op a b ih jh =>
    obtain ⟨P,Q,hp,hq⟩ := ih
    obtain ⟨R,S,hr,hs⟩ := jh
    cases op with
    | add => exact ⟨P*S+R*Q,Q*S,by simp [raw,RawFraction.combine,hp,hq,hr,hs],
        by simp [raw,RawFraction.combine,hq,hs]⟩
    | sub => exact ⟨P*S-R*Q,Q*S,by simp [raw,RawFraction.combine,hp,hq,hr,hs],
        by simp [raw,RawFraction.combine,hq,hs]⟩
    | mul => exact ⟨P*R,Q*S,by simp [raw,RawFraction.combine,hp,hr],
        by simp [raw,RawFraction.combine,hq,hs]⟩
    | div => exact ⟨P*S,Q*R,by simp [raw,RawFraction.combine,hp,hs],
        by simp [raw,RawFraction.combine,hq,hr]⟩

theorem exists_targetPolynomial (e : Tree) (t : ℕ) : ∃ H, e.TargetPolynomial t H := by
  obtain ⟨P,Q,hp,hq⟩ := raw_integral e
  exact ⟨P-C (t : ℤ)*Q,by simp [TargetPolynomial,hp,hq]⟩

theorem TargetPolynomial.root {e : Tree} {x t : ℕ} {H : ℤ[X]}
    (h : e.TargetPolynomial t H) (hv : e.value x = some (t : ℚ)) :
    H.eval (x : ℤ) = 0 := by
  have he := eval_map_apply (Int.castRingHom ℚ) (x : ℤ) (p := H)
  rw [show H.map _ = _ from h] at he
  simp [((raw_eval_of_value hv).2)] at he
  exact_mod_cast he.symm

end RationalExpressions.Consecutive.Tree
