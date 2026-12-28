import Proofs.Expressions.Real.ThreeFoursGaps.Separation
import VerifiedSchanuel

set_option autoImplicit false

/-! ## Discharge Schanuel with the checked proof -/
namespace ThreeFours

/-- Every member of the family from the sixth factorial iterate is missing. -/
theorem missing_from {L : ℕ} (h : A 6 ≤ L) : ¬Writes 3 (Family.N L) :=
  missing_of_schanuel OAI.NumberTheory.Transcendence.schanuel h

/-- A concrete missing integer at the smaller index. -/
theorem smaller_missing : ¬Writes 3 (Family.N (A 6)) :=
  missing_of_schanuel OAI.NumberTheory.Transcendence.schanuel le_rfl

theorem infinitely_many_missing : InfinitelyManyMissing :=
  infinitely_many_of_schanuel OAI.NumberTheory.Transcendence.schanuel

theorem three_fours_not_universal : ¬ (∀ n : ℕ, 0 < n → Writes 3 (n:ℝ)) :=
  infinitely_many_missing.not_universal

alias answer := three_fours_not_universal

end ThreeFours

#print axioms ThreeFours.three_fours_not_universal
#print axioms ThreeFours.infinitely_many_missing
#print axioms ThreeFours.Writes.surface
#print axioms ThreeFours.A₂.separate
#print axioms ThreeFours.QDomain.Table.no_cut
#print axioms ThreeFours.QDomain.Growth.Aim.project
#print axioms ThreeFours.QDomain.Growth.no_unary
#print axioms ThreeFours.QDomain.Growth.factorial_pair
#print axioms ThreeFours.Cancel.multiplier
#print axioms ThreeFours.Cancel.orbit

#print axioms ThreeFours.smaller_missing
