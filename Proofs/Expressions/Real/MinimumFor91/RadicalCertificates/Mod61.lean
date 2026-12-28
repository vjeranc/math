import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Rows

namespace ThreeFours.NinetyOne.Rad
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

namespace P61
def col := eval% columns 61
def pairs := eval% roots 61
def inputs := eval% xs 61
def table := eval% make 61 inputs col pairs

set_option Elab.async false
theorem ok1 : Seeds 61 pairs := by decide +kernel
theorem ok2 : Cols 61 col := by decide +kernel
theorem ok3 : Valid 61 col pairs table inputs := by decide +kernel
theorem pass : Pass 61 table := sound (by decide) ok2 ok1 ok3
end P61

end ThreeFours.NinetyOne.Rad
