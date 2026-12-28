import Math.ThreeFours.DerangementSieve
import Proofs.Expressions.Real.MinimumFor91.Residues

namespace ThreeFours.NinetyOne.DerSum
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
open Residues
local notation "D" => numDerangements

def ps : List ℕ := [16, 7, 11, 13, 19, 41, 43, 53, 61, 73, 79, 101, 131]
def c : Chart := ⟨ps,eval% edges ps,eval% targets91 ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : Valid c := by decide +kernel
abbrev M := c.M
abbrev V := ZMod M
abbrev mag := c.mag
abbrev ts := c.ts

open DerangementMasks (orient)

def masks : List (ℕ × ℕ) := eval% DerangementMasks.masks ps
def allowed (x : V) : Bool := DerangementMasks.allowed masks x

theorem image (m : ℕ) : allowed (orient m (D m : V)) = true :=
  DerangementMasks.image (M := M) (ms := masks) (by decide) (by decide +kernel) m

theorem finite : ∀ t ∈ c.ts, ∀ z ∈ c.mag,
    Der.Rejects allowed ((t:V)+z) ∧ Der.Rejects allowed ((t:V)-z) := by decide +kernel

theorem excludes {k m s : ℕ} {Z B : ℚ} (hz : Atom Z) (hb : 0 < B)
    (sg : |B| = |(91:ℚ)^(2^k:ℕ)+Z|) (e : B^(2^s:ℕ) = (D m:ℚ)) : False := by
  exact Der.excludes ok.1 (ok.hit k) (by decide) (image m) finite hz hb sg e

end ThreeFours.NinetyOne.DerSum
