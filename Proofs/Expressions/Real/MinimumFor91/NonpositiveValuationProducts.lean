import Proofs.Expressions.Real.MinimumFor91.Additive
import Proofs.Expressions.Real.MinimumFor91.DerRatio
import Proofs.Expressions.Real.MinimumFor91.Orbit
import Proofs.Expressions.Real.MinimumFor91.ProdRight

/-! A rational product cannot reach the target when the outer digit has
nonpositive 199-adic valuation. -/
namespace ThreeFours.NinetyOne
open QDomain
set_option autoImplicit false
set_option maxHeartbeats 1500000
local notation "D" => numDerangements

theorem no_product_of_nonpositive_valuation {k s : ℕ} {Z B u : ℚ} (w : Digit Z) (l : p Z ≤ 0) (hb : 0 < B)
    (g : Pair u) (e : |u| = B^(2^s:ℕ)) (f : Table.Scale (T k) Z B) : False := by
  have r := rescale f e.symm
  have pos : 0 < |u| := e.symm ▸ pow_pos hb (2^s:ℕ)
  cases g with
  | lit a => exact Low.fails w l r (.lit a)
  | fact m => exact Low.fails w l r (.fact m)
  | sum a b => exact Low.fails w l r (.sum a b)
  | mul a b => exact Low.fails w l r (.mul a b)
  | pow a b p z eq =>
    rw [abs_of_nonneg z] at r pos
    exact Low.no_power w l r pos a b p eq
  | @div x y a b ny =>
    rw [abs_div] at r pos
    have hx : Digit |x| := ⟨(div_pos_iff_of_pos_right (abs_pos.mpr ny)).mp pos,(magnitude_digit a).2⟩
    have hy : Digit |y| := ⟨abs_pos.mpr ny,(magnitude_digit b).2⟩
    rcases r.orient pos with u|u
    · exact Orbit.excludes w l hx hy u
    rw [inv_div] at u
    exact Orbit.excludes w l hy hx u
  | der m =>
    rw [Nat.abs_cast] at e pos
    have forbid (b : B = D m) : False := Ratio.direct w pos (b ▸ f)
    rcases Der.depths hb e.symm with b|⟨a,v⟩
    · exact forbid b
    by_cases one : D m = 1
    · apply forbid
      rw [one,Nat.cast_one] at a ⊢
      nlinarith
    exact Square.excludes w l hb f a v one

alias no_low_product := no_product_of_nonpositive_valuation

def HighProduct : Prop := ∃ (k s : ℕ) (Z B u : ℚ),
  Digit Z ∧ 0 < p Z ∧ 0 < B ∧ Pair u ∧ |u| = B^(2^s:ℕ) ∧ Table.Scale (T k) Z B

theorem high_or_common (h : Writes 3 (91:ℝ)) : HighProduct ∨ Common := by
  rcases multiplicative h with ⟨k,s,Z,B,u,w,hb,g,e,f⟩|c
  · exact .inl ⟨k,s,Z,B,u,w,lt_of_not_ge (fun l => no_product_of_nonpositive_valuation w l hb g e f),hb,g,e,f⟩
  exact .inr c

end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.high_or_common
