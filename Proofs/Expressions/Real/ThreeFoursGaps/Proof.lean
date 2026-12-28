import Proofs.Expressions.Real.ThreeFoursGaps.Statement
import Proofs.Expressions.Real.ThreeFoursGaps.Witness

namespace Proofs.Expressions.Real.ThreeFoursGaps

theorem proof : Statement :=
  ⟨ThreeFours.infinitely_many_missing, ThreeFours.three_fours_not_universal⟩

end Proofs.Expressions.Real.ThreeFoursGaps
