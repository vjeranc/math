import Proofs.Expressions.Real.MinimumFor91.Cost

namespace ThreeFours.NinetyOne.Residues
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

/-! Each finite set of targets starts at 91 and is closed under squaring.
The initial guess may have any length. Its closure is proved in the kernel. -/
def targets91 (ps : List ℕ) := orbitOf 91 ps

def Valid (c : Chart) : Prop :=
  c.Closed ∧ 91 ∈ c.ts ∧ ∀ t ∈ c.ts, t*t%c.M ∈ c.ts

instance (c : Chart) : Decidable (Valid c) := by unfold Valid; infer_instance

theorem Valid.hit {c : Chart} (a : Valid c) (k : ℕ) :
    ∃ t ∈ c.ts, Rep ((91:ℚ)^(2^k:ℕ)) (t:ZMod c.M) := by
  induction k with
  | zero => exact ⟨91,a.2.1,by simpa using Rep.nat (M:=c.M) 91⟩
  | succ k ih =>
    obtain ⟨t,mt,ht⟩ := ih
    refine ⟨_,a.2.2 _ mt,?_⟩
    rw [pow_succ (2:ℕ),pow_mul,sq,ZMod.natCast_mod,Nat.cast_mul]
    exact ht.mul ht

end ThreeFours.NinetyOne.Residues
