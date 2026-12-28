import Math.NinetyOne.Coverage

/-! The exact first gap for the real-valued three-4s grammar. -/
namespace ThreeFours.NinetyOne
set_option autoImplicit false

theorem first_hundred_iff (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 100) :
    Writes 3 (n : ℝ) ↔ n ≠ 91 := by
  refine ⟨?_, Coverage.first_hundred n lo hi⟩
  rintro w rfl
  exact missing (by simpa using w)

theorem first_missing : IsLeast {n : ℕ | 0 < n ∧ ¬Writes 3 (n : ℝ)} 91 := by
  refine ⟨⟨by decide, by simpa using missing⟩, ?_⟩
  rintro n ⟨pos, neg⟩
  by_contra! h
  exact neg (Coverage.first_hundred n pos (by omega) (by omega))

end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.first_hundred_iff
#print axioms ThreeFours.NinetyOne.first_missing
