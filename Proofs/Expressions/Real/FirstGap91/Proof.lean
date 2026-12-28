import Proofs.Expressions.Real.FirstGap91.Statement
import Proofs.Expressions.Real.FirstGap91.Coverage
import Proofs.Expressions.Real.MinimumFor91.Proof

/-! The exact first gap for the real-valued three-4s grammar. -/
namespace ThreeFours.NinetyOne
set_option autoImplicit false

theorem writable_with_three_fours_iff_ne_91 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 100) :
    Writes 3 (n : ℝ) ↔ n ≠ 91 := by
  refine ⟨?_, Coverage.first_hundred n lo hi⟩
  rintro w rfl
  exact missing (by simpa using w)

theorem least_positive_gap_for_three_fours : IsLeast {n : ℕ | 0 < n ∧ ¬Writes 3 (n : ℝ)} 91 := by
  refine ⟨⟨by decide, by simpa using missing⟩, ?_⟩
  rintro n ⟨pos, neg⟩
  by_contra! h
  exact neg (Coverage.first_hundred n pos (by omega) (by omega))

alias first_hundred_iff := writable_with_three_fours_iff_ne_91
alias first_missing := least_positive_gap_for_three_fours

end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.writable_with_three_fours_iff_ne_91
#print axioms ThreeFours.NinetyOne.least_positive_gap_for_three_fours

namespace Proofs.Expressions.Real.FirstGap91

theorem proof : Statement :=
  ⟨ThreeFours.NinetyOne.least_positive_gap_for_three_fours, ThreeFours.NinetyOne.writable_with_three_fours_iff_ne_91⟩

end Proofs.Expressions.Real.FirstGap91
