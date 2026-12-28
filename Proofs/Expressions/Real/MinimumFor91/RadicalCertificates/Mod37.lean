import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Rows

namespace ThreeFours.NinetyOne.Rad
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

namespace P37
def col := eval% columns 37
def pairs := eval% roots 37
def inputs := eval% xs 37
def table := eval% make 37 inputs col pairs

set_option Elab.async false
theorem ok1 : Seeds 37 pairs := by decide +kernel
theorem ok2 : Cols 37 col := by decide +kernel
theorem ok3 : Valid 37 col pairs table inputs := by decide +kernel
theorem pass : Pass 37 table := sound (by decide) ok2 ok1 ok3
end P37

end ThreeFours.NinetyOne.Rad
