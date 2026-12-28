import Proofs.Expressions.Natural.AlphabetCoverage.Statement
import Math.Shared.NaturalExpressions.Support

namespace ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {k n : ℕ} {S : Finset ℕ}

/-- A value below four requires at least one leaf below four, even with arbitrarily many unary steps. -/
theorem small_input (e : Tree digits k) (h : run id e < 4) :
    ∃ x ∈ used e, x ≤ 3 := by
  obtain ⟨t,ht⟩ := available_iff_cost.mp
    (show available (used e) (run id e) k from ⟨e,rfl,Finset.Subset.refl _⟩)
  obtain ⟨_,_,u⟩ := normalize t
  obtain ⟨x,⟨_,_,hx⟩,l⟩ := u.small_literal (by omega)
  exact ⟨x,hx,l⟩

/-- A decimal alphabet generates every natural number exactly when it contains 0, 1, 2 or 3. -/
theorem coverage (S : Finset ℕ) : covers S ↔ ∃ x ∈ S, x ≤ 3 := by
  constructor
  · intro h
    obtain ⟨k,e,v,u⟩ := h 1
    obtain ⟨x,g,l⟩ := small_input e (by omega)
    exact ⟨x,u g,l⟩
  rintro ⟨x,hx,lx⟩ n
  obtain ⟨k,w⟩ := tiny (L := fun a j => digits a j ∧ a ∈ S)
    (s := x) ⟨1,⟨by omega,rfl⟩,hx⟩ lx n
  exact ⟨k,available_iff_cost.mpr w⟩

end ThreeFours.Quotient.Letters.Variety

namespace Proofs.Expressions.Natural.AlphabetCoverage

open ThreeFours.Quotient.Letters.Variety

/-- For the natural rules, the single target 1 tests coverage of all natural numbers. -/
theorem covers_iff_reaches_one (S : Finset ℕ) :
    covers S ↔ ∃ k, available S 1 k := by
  refine ⟨fun h => h 1, ?_⟩
  rintro ⟨_, e, he, hu⟩
  obtain ⟨x, hx, lt⟩ := small_input e (by omega)
  exact (coverage S).mpr ⟨x, hu hx, lt⟩

/-- Classify all decimal alphabets that generate every natural target. -/
theorem proof : Statement := coverage

end Proofs.Expressions.Natural.AlphabetCoverage
