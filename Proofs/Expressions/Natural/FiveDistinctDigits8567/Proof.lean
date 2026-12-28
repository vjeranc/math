import Proofs.Expressions.Natural.FiveDistinctDigits8567.Statement
import Proofs.Expressions.Natural.FiveDistinctDigits8567.Soundness
import Proofs.Expressions.Natural.FiveDistinctDigits8567.OmitClass3
import Proofs.Expressions.Natural.FiveDistinctDigits8567.OmitClass4
import Proofs.Expressions.Natural.FiveDistinctDigits8567.OmitClass5
import Proofs.Expressions.Natural.FiveDistinctDigits8567.OmitClass7
import Proofs.Expressions.Natural.FiveDistinctDigits8567.OmitClass8

namespace ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {k : ℕ}

theorem cert_exists (x : ℕ) (hx : x ∈ basis) : ∃ c : Cert, check c x = true := by
  simp only [basis,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨c3,valid3⟩
  · exact ⟨c4,valid4⟩
  · exact ⟨c5,valid5⟩
  · exact ⟨c7,valid7⟩
  exact ⟨c8,valid8⟩

/-- Every expression for 8567 with at most five leaves meets all five digit classes. -/
theorem all_classes (e : Tree digits k) (v : run id e = T) (hk : k ≤ 5) :
    basis ⊆ (used e).image key := by
  intro x hx
  by_contra miss
  obtain ⟨c,hc⟩ := cert_exists x hx
  have f : ∀ a j, a ∈ used e → digits a j →
      ∃ t : Tree (minusClass x) j, run id t = a ∧ used t ⊆ used e := by
    intro a j g h
    have d : key a ≠ x := fun z => miss (Finset.mem_image.mpr ⟨a,g,z⟩)
    exact ⟨.atom a j ⟨h.1,h.2,d⟩,rfl,Finset.singleton_subset_iff.mpr g⟩
  obtain ⟨t,u,_⟩ := subst_leaves _ e f
  exact (exclude hc t (u.trans v)).not_ge hk

/-- At least five distinct digits occur in any expression for 8567 of cost at most five. -/
theorem five_needed (e : Tree digits k) (v : run id e = 8567) (hk : k ≤ 5) :
    5 ≤ (used e).card := by
  have h := (Finset.card_le_card (all_classes e v hk)).trans Finset.card_image_le
  rwa [show basis.card = 5 by decide] at h

def witness : Tree digits 5 :=
  .add (.mul (.der (.fact a3)) (.add (.fact a4) a7)) (.mul (.der a5) a8)

/-- The witness for 8567 is optimal in total digit count. -/
theorem minimum : IsLeast (costs digits id 8567) 5 := by
  refine ⟨⟨witness,by decide +kernel⟩,?_⟩
  rintro j ⟨e,he⟩
  by_cases hj : j ≤ 5
  · exact (five_needed e he hj).trans (size e)
  omega

end ThreeFours.Quotient.Letters.Variety

namespace Proofs.Expressions.Natural.FiveDistinctDigits8567
open ThreeFours.Quotient.Letters.Variety

open ThreeFours.Quotient

/-- Every length-five expression for 8567 uses five different digits. -/
theorem shortest_uses_five_distinct_digits (e : Tree digits 5) (h : run id e = 8567) :
    (used e).card = 5 :=
  le_antisymm (size e) (five_needed e h le_rfl)

/-- The minimum cost of 8567 and the number of different digits at that cost are both five. -/
theorem proof : Statement :=
  ⟨minimum, shortest_uses_five_distinct_digits⟩

end Proofs.Expressions.Natural.FiveDistinctDigits8567
