import Math.Shared.NaturalExpressions.Leaves
import Math.Shared.Minima

namespace ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false
set_option maxHeartbeats 2400000
def basis : Finset ℕ := {3,4,5,7,8}
def digits (x k : ℕ) := x ≤ 9 ∧ k = 1

variable {k : ℕ}

theorem size (e : Tree digits k) : (used e).card ≤ k := by
  induction e with
  | atom _ _ h => simp [used,h.2]
  | der _ ih | fact _ ih => exact ih
  | add _ _ h g | mul _ _ h g | pow _ _ h g =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h g)

def a3 : Tree digits 1 := .atom 3 1 (by unfold digits; decide)
def a4 : Tree digits 1 := .atom 4 1 (by unfold digits; decide)
def a5 : Tree digits 1 := .atom 5 1 (by unfold digits; decide)
def a7 : Tree digits 1 := .atom 7 1 (by unfold digits; decide)
def a8 : Tree digits 1 := .atom 8 1 (by unfold digits; decide)

def available (S : Finset ℕ) (n k : ℕ) :=
  ∃ e : Tree digits k, run id e = n ∧ used e ⊆ S

/-- Restricting the digits in a tree is equivalent to restricting the leaf relation. -/
theorem available_iff_cost {S : Finset ℕ} {n : ℕ} :
    available S n k ↔ k ∈ costs (fun a j => digits a j ∧ a ∈ S) id n := by
  constructor
  · rintro ⟨e,rfl,sub⟩
    obtain ⟨t,h,_⟩ := subst_leaves (M := fun a j => digits a j ∧ a ∈ S) S e
      (fun a j ha w => ⟨.atom a j ⟨w,sub ha⟩,rfl,Finset.singleton_subset_iff.mpr (sub ha)⟩)
    exact ⟨t,h⟩
  rintro ⟨e,rfl⟩
  exact subst_leaves S e (fun a j _ w =>
    ⟨.atom a j w.1,rfl,Finset.singleton_subset_iff.mpr w.2⟩)

def preserves (S : Finset ℕ) :=
  ∀ n k, IsLeast (costs digits id n) k → available S n k

def covers (S : Finset ℕ) := ∀ n, ∃ k, available S n k

theorem positive (e : Tree digits k) : 0 < k := by
  induction e with
  | atom _ _ h => exact h.2.symm ▸ Nat.zero_lt_one
  | der _ h | fact _ h => exact h
  | add _ _ h _ | mul _ _ h _ | pow _ _ h _ => omega

/-- Cost spectrum for a fixed alphabet of decimal digits. -/
def restricted (S : Finset ℕ) (n : ℕ) := {k : ℕ | available S n k}

theorem restricted_subset (S : Finset ℕ) (n : ℕ) :
    restricted S n ⊆ costs digits id n := by
  rintro k ⟨e, he, _⟩
  exact ⟨e, he⟩

theorem preserves_iff_minima (S : Finset ℕ) :
    preserves S ↔ ∀ n k, IsLeast (costs digits id n) k → IsLeast (restricted S n) k := by
  constructor
  · intro h n k m
    exact (ExpressionCost.restrict_iff (restricted_subset S n) m).mpr (h n k m)
  · intro h n k m
    exact (h n k m).1

theorem digit_minimum {n : ℕ} (h : n ≤ 9) : IsLeast (costs digits id n) 1 := by
  apply ExpressionCost.unit_minimum
  · exact ⟨.atom n 1 ⟨h,rfl⟩,rfl⟩
  rintro i ⟨e,_⟩
  exact positive e

end ThreeFours.Quotient.Letters.Variety
