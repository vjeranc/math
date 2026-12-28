import Math.FourCountBounds.Lookup
import Math.FourCountBounds.BatchUpper

namespace ThreeFours.Batch.Lookup
set_option autoImplicit false
set_option maxHeartbeats 6000000
def empty := Array.replicate 2000001 (0:ℕ)
def index := fill (fill (fill (fill empty 1 (0::entries1)) 2 entries2) 3 entries3) 4 [91]

def targets := (91 :: 0 :: (entries1 ++ entries2)) ++ entries3

end ThreeFours.Batch.Lookup

namespace Proofs.Expressions.Real.MinimumTable
open ThreeFours.Batch ThreeFours.Batch.Lookup

/-- All reported minima are exact. Zero denotes an unknown cost. -/
def Statement : Prop :=
  Sound index ∧ (∀ n, read index n ≠ 0 ↔ n ∈ targets) ∧
  targets.length = 2944 ∧ targets.Nodup ∧ entries3.length = 2763 ∧
  ∀ n ∈ entries3, Minimum n 3

end Proofs.Expressions.Real.MinimumTable
