import Proofs.Expressions.Real.MinimumFor91.NonpositiveValuationProducts
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Intersection

set_option autoImplicit false

namespace ThreeFours.NinetyOne
open QDomain Cancel

def HighCommon : Prop := ∃ (k h : ℕ) (X Y q Q Z : ℚ),
  Digit X ∧ Digit Y ∧ Digit Z ∧ 0 < p Z ∧ SumData X Y q Q h ∧ Relation ((91:ℚ)^(2^k*h)) Q Z

theorem high (h : Writes 3 (91:ℝ)) : HighProduct ∨ HighCommon := by
  rcases high_or_common h with a|⟨k,d,X,Y,q,Q,Z,wx,wy,w,s,e⟩
  · exact .inl a
  exact .inr ⟨k,d,X,Y,q,Q,Z,wx,wy,w,lt_of_not_ge (fun l => Rad.no_shared_radical_of_nonpositive_valuation wx wy w l s e),s,e⟩

end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.high
