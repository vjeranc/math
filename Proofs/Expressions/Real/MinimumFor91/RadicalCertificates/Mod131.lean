import Proofs.Expressions.Real.MinimumFor91.RadicalCertificates.Rows

namespace ThreeFours.NinetyOne.Rad
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 32768

namespace P131
def col := eval% columns 131
def pairs := eval% roots 131
def inputs := eval% xs 131
def table := eval% make 131 inputs col pairs

set_option Elab.async false
theorem ok1 : Seeds 131 pairs := by decide +kernel
theorem ok2 : Cols 131 col := by decide +kernel
theorem ok3 : Valid 131 col pairs table inputs := by decide +kernel
theorem pass : Pass 131 table := sound (by decide) ok2 ok1 ok3
end P131

end ThreeFours.NinetyOne.Rad
