import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Rows

namespace ThreeFours.NinetyOne.Rad
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

namespace P101
def col := eval% columns 101
def pairs := eval% roots 101
def inputs := eval% xs 101
def table := eval% make 101 inputs col pairs

set_option Elab.async false
theorem ok1 : Seeds 101 pairs := by decide +kernel
theorem ok2 : Cols 101 col := by decide +kernel
theorem ok3 : Valid 101 col pairs table inputs := by decide +kernel
theorem pass : Pass 101 table := sound (by decide) ok2 ok1 ok3
end P101

end ThreeFours.NinetyOne.Rad
