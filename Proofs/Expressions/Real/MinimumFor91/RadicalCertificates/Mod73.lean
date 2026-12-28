import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Rows

namespace ThreeFours.NinetyOne.Rad
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

namespace P73
def col := eval% columns 73
def pairs := eval% roots 73
def inputs := eval% xs 73
def table := eval% make 73 inputs col pairs

set_option Elab.async false
theorem ok1 : Seeds 73 pairs := by decide +kernel
theorem ok2 : Cols 73 col := by decide +kernel
theorem ok3 : Valid 73 col pairs table inputs := by decide +kernel
theorem pass : Pass 73 table := sound (by decide) ok2 ok1 ok3
end P73

end ThreeFours.NinetyOne.Rad
