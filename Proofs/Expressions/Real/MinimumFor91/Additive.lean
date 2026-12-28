import Math.ThreeFours.SingleDigit
import Proofs.Expressions.Real.MinimumFor91.AdditiveSieve
import Proofs.Expressions.Real.MinimumFor91.LargeDiv
import Proofs.Expressions.Real.MinimumFor91.SmallDiv
import Proofs.Expressions.Real.MinimumFor91.DerSum
import Proofs.Expressions.Real.MinimumFor91.Scale

/-! No final sum or difference can give a dyadic power of 91. -/
namespace ThreeFours.NinetyOne
open QDomain
set_option autoImplicit false

export SingleDigit (magnitude_digit)

theorem no_additive {x y : ℚ} (wx : Atom x) (wy : Shadow y) (h : Outer 91 (x+y)) : False := by
  obtain ⟨s,u,g,e⟩ := wy
  have mark := Simple.Mark.outer wx h e
  have ny : y ≠ 0 := by
    intro z
    rw [z,add_zero] at h
    exact no_one wx h.hit
  obtain ⟨k,eq⟩ := h
  obtain ⟨z,wz,out⟩ := Residues.translate_eq wx eq
  rw [← abs_abs y] at out
  cases g with
  | lit a => exact mark.conflict (.lit a)
  | fact m => exact mark.conflict (.fact m)
  | sum a b => exact mark.conflict (.sum a b)
  | mul a b => exact mark.conflict (.mul a b)
  | pow a b p _ eq => exact mark.power a b p eq
  | der m => exact DerSum.excludes (m:=m) (s:=s) wz (abs_pos.mpr ny) out (by rw [← e,Nat.abs_cast])
  | @div a b wa wb nb =>
      have d : |y|^(2^s:ℕ) = |a| / |b| := by rw [← e,abs_div]
      have r := SmallDiv.vanishes wz out (magnitude_digit wa) (magnitude_digit wb)
        (abs_pos.mpr nb) d
      exact LargeDiv.excludes wz (abs_pos.mpr ny) out (magnitude_digit wa) (magnitude_digit wb)
        (abs_pos.mpr nb) d (Growth.high (magnitude_digit wb) (abs_pos.mpr nb) r)

def ProductCase : Prop := ∃ (k s : ℕ) (Z B u : ℚ),
  Digit Z ∧ 0 < B ∧ Pair u ∧ |u| = B^(2^s:ℕ) ∧ Table.Scale (T k) Z B

theorem products (h : Cut 91) : ProductCase := by
  obtain ⟨x,y,wx,wy,f|f⟩ := h
  · exact (no_additive wx wy f).elim
  obtain ⟨s,u,g,e⟩ := wy
  have pos : ∀ {w : ℚ}, Outer 91 w → w ≠ 0 := by
    rintro w ⟨k,hk⟩
    exact abs_ne_zero.mp (hk.trans_ne (Tpos k).ne')
  have nz : x ≠ 0 ∧ y ≠ 0 := by
    constructor <;> rintro rfl <;> rcases f with f|f|f <;> apply pos f <;> simp
  have goal : ∃ k, Table.Scale (T k) |x| |y| := by
    rcases f with ⟨k,h⟩|⟨k,h⟩|⟨k,h⟩
    · exact ⟨k,.inl (by rw [abs_mul,mul_comm] at h; exact h.symm)⟩
    · rw [abs_div] at h
      exact ⟨k,.inr (.inr ((div_eq_iff (abs_ne_zero.mpr nz.2)).mp h))⟩
    · rw [abs_div] at h
      exact ⟨k,.inr (.inl ((div_eq_iff (abs_ne_zero.mpr nz.1)).mp h))⟩
  obtain ⟨k,f⟩ := goal
  exact ⟨k,s,|x|,|y|,u,⟨abs_pos.mpr nz.1,(magnitude_digit wx).2⟩,abs_pos.mpr nz.2,g,e,f⟩

theorem multiplicative (h : Writes 3 (91:ℝ)) : ProductCase ∨ Common :=
  (sharp h).imp_left products

end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.no_additive
#print axioms ThreeFours.NinetyOne.multiplicative
