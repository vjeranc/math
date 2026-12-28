import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Rows

namespace ThreeFours.NinetyOne.Rad
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

namespace P43
def col := eval% columns 43
def pairs := eval% roots 43
def inputs := eval% xs 43
def table := eval% make 43 inputs col pairs

set_option Elab.async false
theorem ok1 : Seeds 43 pairs := by decide +kernel
theorem ok2 : Cols 43 col := by decide +kernel
theorem ok3 : Valid 43 col pairs table inputs := by decide +kernel
theorem pass : Pass 43 table := sound (by decide) ok2 ok1 ok3
end P43

end ThreeFours.NinetyOne.Rad
