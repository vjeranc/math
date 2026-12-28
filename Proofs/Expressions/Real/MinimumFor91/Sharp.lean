import Proofs.Expressions.Real.MinimumFor91.Reduction91

/-! The exact rational inputs to the two obstructions for 91.
The final squaring step keeps membership in the original one-digit set.
This strengthens the coarser Entry conclusion in Cancel.to_entries. -/

namespace ThreeFours.NinetyOne
open QDomain Cancel
set_option autoImplicit false

abbrev Digit := PositiveDigit

def Common : Prop := ∃ (k h : ℕ) (X Y q Q Z : ℚ),
    Digit X ∧ Digit Y ∧ Digit Z ∧ SumData X Y q Q h ∧ Relation ((91:ℚ)^(2^k*h)) Q Z

alias to_digits := ThreeFours.Cancel.to_digits

/-- The arithmetic argument needs only these two exact obstructions. -/
theorem sharp (w : Writes 3 (91:ℝ)) : Cut 91 ∨ Common := by
  rcases projected w with cut|⟨l,_,_,u,irr,v,e⟩
  · exact .inl cut
  refine .inr ⟨l,?_⟩
  simpa only [Nat.cast_ofNat] using to_digits (by decide : 0 < 91) u irr v e

end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.sharp
