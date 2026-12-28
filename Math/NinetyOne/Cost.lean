import Math.NinetyOne.Sharp

/-! The minimum cost of 91 lies between three and four.
Result.lean discharges both hypotheses of cost_of_exclusions. -/
namespace ThreeFours.NinetyOne
open QDomain
set_option autoImplicit false

theorem upper : Writes 4 (91:ℝ) := by
  have point : Writes 1 ((2:ℝ)/5) := .lit (by norm_num [Literal])
  have repeat4 : Writes 1 ((4:ℝ)/9) := .lit (by norm_num [Literal])
  have ninety := four.div (repeat4.sub point) (by norm_num)
  have w := ninety.add one_digit_one
  norm_num at w
  exact w

theorem lower {k : ℕ} (w : Writes k (91:ℝ)) : 3 ≤ k := by
  have pos := w.positive
  by_contra! h
  obtain rfl|rfl : k = 1 ∨ k = 2 := by omega
  · exact one w ⟨1,1,by decide,by norm_num⟩
  · exact two w

theorem cost_of_exclusions (rational : ¬Cut 91) (shared : ¬Common) :
    IsLeast {k : ℕ | Writes k (91:ℝ)} 4 := by
  refine ⟨upper,?_⟩
  intro k w
  change Writes k (91:ℝ) at w
  have l := lower w
  by_contra! h
  obtain rfl : k = 3 := by omega
  exact (sharp w).elim rational shared

end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.upper
#print axioms ThreeFours.NinetyOne.lower
#print axioms ThreeFours.NinetyOne.cost_of_exclusions
