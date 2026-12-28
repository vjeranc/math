import Proofs.Expressions.Natural.MinimalAlphabet34578.Statement
import Math.Shared.NaturalExpressions.Increasing

namespace ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {k n : ℕ} {S : Finset ℕ}

/-- Replace every decimal leaf by an expression of the same unit cost over 3, 4, 5, 7 and 8. -/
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

/-- An expression of any attainable cost can be chosen to use at most five distinct digits. -/
theorem five_suffice (n k : ℕ) (h : k ∈ costs digits id n) :
    ∃ e : Tree digits k, run id e = n ∧ (used e).card ≤ 5 := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨t,u,w⟩ := reduce a
  exact ⟨t,u,(Finset.card_le_card w).trans (by decide : basis.card ≤ 5)⟩

theorem low_basis (h : n ∈ basis) : n ≤ 8 := by
  simp [basis] at h
  omega

theorem no_fact (x : ℕ) : x.factorial ∉ basis := by
  by_cases h : x < 4
  · interval_cases x <;> decide
  intro u
  have g : 24 ≤ x.factorial :=
    (show 24 ≤ (4:ℕ).factorial by decide).trans (Nat.factorial_le (by omega))
  have := low_basis u
  omega

theorem no_der (x : ℕ) : numDerangements x ∉ basis := by
  by_cases h : x ≤ 4
  · interval_cases x <;> decide
  intro u
  have g : 9 ≤ numDerangements x :=
    (show 9 ≤ 4 * numDerangements 4 by decide).trans (large_D (by decide) (by omega))
  have := low_basis u
  omega

/-- Each of the five targets must itself occur if attained at cost one. -/
theorem forced (e : Tree digits k) (hk : k=1) (h : run id e ∈ basis) :
    run id e ∈ used e := by
  cases e with
  | atom _ _ _ => simp [run,used]
  | fact t => exact absurd h (no_fact (run id t))
  | der t => exact absurd h (no_der (run id t))
  | add a b | mul a b | pow a b =>
    have u := positive a
    have v := positive b
    omega

/-- All ten-digit minima survive a restriction exactly when the five required digits remain. -/
theorem classification (S : Finset ℕ) : preserves S ↔ basis ⊆ S := by
  constructor
  · intro h n hn
    have opt := digit_minimum ((low_basis hn).trans (by decide : 8 ≤ 9))
    obtain ⟨e,rfl,w⟩ := h _ _ opt
    exact w (forced e rfl hn)
  intro w n k h
  obtain ⟨a,rfl⟩ := h.1
  obtain ⟨e,u,f⟩ := reduce a
  exact ⟨e,u,f.trans w⟩

/-- Among alphabets of size at most five, only the basis preserves every minimum. -/
theorem unique_smallest (S : Finset ℕ) :
    preserves S ∧ S.card ≤ 5 ↔ S = basis := by
  rw [classification]
  constructor
  · rintro ⟨h,g⟩
    exact (Finset.eq_of_subset_of_card_le h (g.trans (by decide))).symm
  rintro rfl
  exact ⟨Finset.Subset.refl _,by decide⟩

end ThreeFours.Quotient.Letters.Variety

namespace Proofs.Expressions.Natural.MinimalAlphabet34578

open ThreeFours.Quotient ThreeFours.Quotient.Letters.Variety

/-- Keeping the five required digits preserves every attainable length, including
all lengths above the minimum that were possible with the full alphabet. -/
theorem preserves_all_costs_iff (S : Finset ℕ) :
    (∀ n : ℕ, restricted S n = costs digits id n) ↔ basis ⊆ S := by
  constructor
  · intro h
    apply (classification S).mp
    intro n k optimal
    change k ∈ restricted S n
    rw [h n]
    exact optimal.1
  intro h n
  apply Set.Subset.antisymm (restricted_subset S n)
  rintro k ⟨e, he⟩
  obtain ⟨t, ht, hu⟩ := reduce e
  exact ⟨t, ht.trans he, hu.trans h⟩

/-- The minimum-preserving alphabets are the supersets of {3, 4, 5, 7, 8}. -/
theorem proof : Statement := classification

end Proofs.Expressions.Natural.MinimalAlphabet34578
