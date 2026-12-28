import Math.Shared.FiniteChecks
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod31
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod43
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod127
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod131
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod23
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod73
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod79
import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Mod101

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
  pick P23.table (x%23) (y%23) &&&
  pick P73.table (x%73) (y%73) &&&
  pick P79.table (x%79) (y%79) &&&
  pick P101.table (x%101) (y%101)

theorem joint_residue_mask_eq_zero : ∀ x ∈ mag, ∀ y ∈ mag, x ≤ y → mask x y = 0 := by
  iterate 2 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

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
  have ordered {X Y q : ℚ} {x y : ℕ} (s : Coordinates X Y q Q (2^(j+1)))
      (mx : x ∈ mag) (my : y ∈ mag) (hx : Rep X (x:V)) (hy : Rep Y (y:V))
      (le : x ≤ y) : False := by
    have a : (mask x y).testBit v.2 = true := by
      simp only [mask,Nat.testBit_and,Bool.true_and,
        P31.pass s mx hx hy mv h,
        P43.pass s mx hx hy mv h,
        P127.pass s mx hx hy mv h,
        P131.pass s mx hx hy mv h,
        P23.pass s mx hx hy mv h,
        P73.pass s mx hx hy mv h,
        P79.pass s mx hx hy mv h,
        P101.pass s mx hx hy mv h]
    rw [joint_residue_mask_eq_zero x mx y my le] at a
    simp at a
  rcases le_total x y with le|le
  · exact ordered (coordinates s) mx my hx hy le
  have nq : q ≠ 0 := by
    intro z
    have eq := s.ratio
    rw [z,zero_pow s.pos.ne',mul_zero] at eq
    exact wy.1.ne' eq.symm
  exact ordered ((coordinates s).swap nq) my mx hy hx le

alias excludes := no_shared_radical_of_nonpositive_valuation

end ThreeFours.NinetyOne.Rad
