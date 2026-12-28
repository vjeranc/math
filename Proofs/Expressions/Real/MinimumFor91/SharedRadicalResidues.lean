import Math.Shared.FiniteChecks
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod31
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod43
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod127
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod131
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod61
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod73
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod37
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod101
import Proofs.Expressions.Real.MinimumFor91.NonpositiveValuationProducts

/-! For the shared radical case, intersect eight modular tests.
Every candidate is eliminated when the outer 199-adic valuation is nonpositive. -/
namespace ThreeFours.NinetyOne.Rad
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

open Cancel
def mask (x y : ℕ) :=
  pick P31.table (x%31) (y%31) &&&
  pick P43.table (x%43) (y%43) &&&
  pick P127.table (x%127) (y%127) &&&
  pick P131.table (x%131) (y%131) &&&
  pick P61.table (x%61) (y%61) &&&
  pick P73.table (x%73) (y%73) &&&
  pick P37.table (x%37) (y%37) &&&
  pick P101.table (x%101) (y%101)

theorem joint_residue_mask_eq_zero : ∀ x ∈ mag, ∀ y ∈ mag, mask x y = 0 := by
  iterate 2 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

alias empty := joint_residue_mask_eq_zero

theorem no_shared_radical_of_nonpositive_valuation {X Y q Q Z : ℚ} {k h : ℕ}
    (wx : Digit X) (wy : Digit Y) (w : Digit Z) (l : p Z ≤ 0) (s : SumData X Y q Q h)
    (e : Relation ((91:ℚ)^(2^k*h)) Q Z) : False := by
  obtain ⟨j,rfl⟩ := s.dyadic
  rw [← pow_add,← Nat.add_assoc] at e
  obtain ⟨u,mu,h⟩ := points w l wx wy s (k:=k+j) e
  obtain ⟨x,mx,hx⟩ := digit wx
  obtain ⟨y,my,hy⟩ := digit wy
  have indexed : u ∈ candidates.zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst]; exact mu
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp indexed
  have a : (mask x y).testBit v.2 = true := by
    simp only [mask,Nat.testBit_and,Bool.true_and,
      P31.pass s mx hx hy mv h,
      P43.pass s mx hx hy mv h,
      P127.pass s mx hx hy mv h,
      P131.pass s mx hx hy mv h,
      P61.pass s mx hx hy mv h,
      P73.pass s mx hx hy mv h,
      P37.pass s mx hx hy mv h,
      P101.pass s mx hx hy mv h]
  rw [joint_residue_mask_eq_zero x mx y my] at a
  simp at a

alias excludes := no_shared_radical_of_nonpositive_valuation

end ThreeFours.NinetyOne.Rad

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
