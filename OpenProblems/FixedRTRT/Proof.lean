import OpenProblems.FixedRTRT.Statement
import OpenProblems.FixedRTRT.Classification

/-!
# Reduction to the A-orbit

The parameterization by actual returns is unconditional. The proposed finite
list of representatives is exhaustive exactly when no index at least five
returns. No proof of that last assertion is known here.
-/

namespace OpenProblems.FixedRTRT

open Forests Forests.Tree

/-- This covers arbitrary forests, including all expansions of a reduced
shape that satisfy the two mirror conditions. -/
theorem by_returns : ∀ f, FixedRTRT f ↔ ∃ p, Generated p ∧ IsLift p f :=
  (lifts_iff Generated).mpr fun p => (generated_iff p).mpr

/-- The possible primitive reductions are exactly the generated shapes. -/
theorem primitive_range (p : Tree) :
    (∃ f, FixedRTRT f ∧ node (primList f) = p) ↔ Generated p :=
  (realized_iff p).trans (generated_iff p).symm

/-- Both necessity and sufficiency of the finite list, as a range equality. -/
theorem statement_iff_range : Statement ↔ ∀ p,
    (∃ f, FixedRTRT f ∧ node (primList f) = p) ↔ p ∈ knownPrimFixedM2Trees := by
  unfold Statement
  rw [lifts_iff (fun p => p ∈ knownPrimFixedM2Trees)]
  constructor
  · intro h p
    rw [realized_iff]
    exact ⟨h p, known_fixed⟩
  · intro h p hp
    exact (h p).mp ((realized_iff p).mpr hp)

/-- A later return would falsify the proposed list, and every omission
would require such a return. -/
theorem statement_iff_noReturn : Statement ↔ NoReturn := by
  rw [statement_iff_range]
  constructor
  · intro h
    apply noReturn_iff.mpr
    intro k hk he
    obtain ⟨x, hfix, hnew⟩ := new_tree_of_return k hk he
    exact hnew ((h x).mp ((realized_iff x).mpr hfix))
  · intro hn p
    rw [realized_iff]
    exact ⟨conditional_classification hn p, known_fixed⟩

theorem statement_iff_returnTimes : Statement ↔ ReturnTimes := by
  rw [statement_iff_noReturn]
  constructor
  · intro hn k
    refine ⟨hn k, ?_⟩
    rintro (rfl | rfl | rfl | rfl) <;> simp [A, W, rList, tList, leaf]
  · exact fun h k => (h k).mp

/-- The argument still needs a proof excluding isolated later returns. -/
theorem proof (h : ∀ k ≥ 5, rList (A k) ≠ A k) : Statement :=
  statement_iff_noReturn.mpr (noReturn_iff.mpr h)

end OpenProblems.FixedRTRT
