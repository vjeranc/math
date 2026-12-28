import Math.Digits.Basis
import Math.Shared.NaturalExpressions.Realization

namespace ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false

/-- Keeping a digit's unit price preserves all costs of trees that use it. -/
theorem restrict_to_prices {S : Finset ℕ} {L : ℕ → ℕ → Prop}
    (unit : ∀ a ∈ S, L a 1) (n : ℕ) : restricted S n ⊆ costs L id n := by
  rintro k ⟨e, rfl, sub⟩
  have f : ∀ a j, a ∈ used e → digits a j →
      ∃ t : Tree L j, run id t = a ∧ used t ⊆ S := by
    rintro a j ha ⟨_,rfl⟩
    exact ⟨.atom a 1 (unit a (sub ha)),rfl,Finset.singleton_subset_iff.mpr (sub ha)⟩
  obtain ⟨t,h,_⟩ := subst_leaves S e f
  exact ⟨t,h⟩

/-- Each real one-four realization of the permitted digits lifts through the tree. -/
theorem restrict_to_real {S : Finset ℕ} (unit : ∀ a ∈ S, Writes 1 (a : ℝ))
    (n : ℕ) : restricted S n ⊆ {k : ℕ | Writes k (n : ℝ)} := by
  rintro k ⟨e,rfl,sub⟩
  apply e.realize
  rintro a j ha ⟨_,rfl⟩
  exact unit a (sub ha)

theorem fours_subset_real (n : ℕ) :
    restricted {4} n ⊆ {k : ℕ | Writes k (n : ℝ)} := by
  apply restrict_to_real
  intro a ha
  obtain rfl : a = 4 := Finset.mem_singleton.mp ha
  simpa using four

end ThreeFours.Quotient.Letters.Variety
