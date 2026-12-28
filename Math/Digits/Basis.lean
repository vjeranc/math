import Math.Shared.NaturalExpressions.Leaves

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

theorem reduce (e : Tree digits k) :
    ∃ t : Tree digits k, run id t=run id e ∧ used t ⊆ basis := by
  apply subst_leaves
  rintro a j _ ⟨ha,rfl⟩
  interval_cases a
  · exact ⟨.der (.der (.der a3)),by decide,by decide⟩
  · exact ⟨.der (.der a3),by decide,by decide⟩
  · exact ⟨.der a3,by decide,by decide⟩
  · exact ⟨a3,rfl,by decide⟩
  · exact ⟨a4,rfl,by decide⟩
  · exact ⟨a5,rfl,by decide⟩
  · exact ⟨.fact a3,by decide,by decide⟩
  · exact ⟨a7,rfl,by decide⟩
  · exact ⟨a8,rfl,by decide⟩
  exact ⟨.der a4,by decide,by decide⟩

theorem five_suffice (n k : ℕ) (h : k ∈ costs digits id n) :
    ∃ e : Tree digits k, run id e = n ∧ (used e).card ≤ 5 := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨t,u,w⟩ := reduce a
  exact ⟨t,u,(Finset.card_le_card w).trans (by decide : basis.card ≤ 5)⟩

end ThreeFours.Quotient.Letters.Variety
