import Mathlib.Order.WellFoundedSet
import Mathlib.Order.Minimal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! No assumptions on the operations or on reachability are needed here. -/
namespace LiteralPrices
set_option autoImplicit false
variable {d : ℕ}
abbrev Counts (d : ℕ) := Fin d → ℕ
def front (S : Set (Counts d)) : Set (Counts d) := {v | Minimal (· ∈ S) v}

theorem finite_front (S : Set (Counts d)) : (front S).Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne h
  exact hne (le_antisymm h (hy.2 hx.1 h))

theorem dominated (S : Set (Counts d)) {x : Counts d} (hx : x ∈ S) :
    ∃ y ∈ front S, y ≤ x := by
  obtain ⟨y,h,g⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ S) x hx
  exact ⟨y,g,h⟩

def price (w v : Counts d) := ∑ i, w i * v i

theorem mono (w : Counts d) : Monotone (price w) := by
  intro x y h
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (h i))

theorem costs_iff (S : Set (Counts d)) (f : Counts d → ℕ) (hm : Monotone f) (b : ℕ) :
    (∃ x ∈ S, f x ≤ b) ↔ ∃ y ∈ front S, f y ≤ b := by
  constructor
  · rintro ⟨x,hx,hb⟩
    obtain ⟨y,hy,h⟩ := dominated S hx
    exact ⟨y,hy,(hm h).trans hb⟩
  rintro ⟨y,h,g⟩
  exact ⟨y,h.1,g⟩

theorem minimum_iff (S : Set (Counts d)) (w : Counts d) (k : ℕ) :
    IsLeast (price w '' S) k ↔ IsLeast (price w '' front S) k := by
  have sub : price w '' front S ⊆ price w '' S :=
    Set.image_mono (fun _ hx => hx.1)
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := h.1
    obtain ⟨y,hy,le⟩ := dominated S hx
    exact ⟨⟨y,hy,le_antisymm (mono w le) (h.2 (sub ⟨y,hy,rfl⟩))⟩,
      fun _ hz => h.2 (sub hz)⟩
  intro h
  refine ⟨sub h.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,le⟩ := dominated S hx
  exact le_trans (h.2 ⟨y,hy,rfl⟩) (mono w le)

end LiteralPrices
