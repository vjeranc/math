import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Rows

namespace ThreeFours.NinetyOne.Rad
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

namespace P79
def col := eval% columns 79
def pairs := eval% roots 79
def inputs := eval% xs 79
def table := eval% make 79 inputs col pairs

set_option Elab.async false
theorem ok1 : Seeds 79 pairs := by decide +kernel
theorem ok2 : Cols 79 col := by decide +kernel
theorem ok3 : Valid 79 col pairs table inputs := by decide +kernel
theorem pass : Pass 79 table := sound (by decide) ok2 ok1 ok3
end P79

end ThreeFours.NinetyOne.Rad
