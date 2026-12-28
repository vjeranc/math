import Proofs.ThreeFoursNonUniversal.Statement
import Proofs.ThreeFoursNonUniversal.Witness

namespace Proofs.ThreeFoursNonUniversal

theorem proof : Statement :=
  ⟨ThreeFours.infinitely_many_missing, ThreeFours.three_fours_not_universal⟩

end Proofs.ThreeFoursNonUniversal
