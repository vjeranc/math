import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Nat.Basic

/-! Exact minima for any cost set. No finiteness assumption is needed. -/
namespace ExpressionCost
set_option autoImplicit false
variable {S T : Set ℕ} {a b k : ℕ}

/-- A lower bound leaves only the interval [a,b) to exclude. -/
theorem minimum_of_window (w : b ∈ S) (lo : ∀ i ∈ S, a ≤ i)
    (gap : ∀ i, a ≤ i → i < b → i ∉ S) : IsLeast S b := by
  refine ⟨w, ?_⟩
  intro i hi
  exact le_of_not_gt (fun h => gap i (lo i hi) h hi)

theorem unit_minimum (w : 1 ∈ S) (pos : ∀ i ∈ S, 0 < i) : IsLeast S 1 :=
  minimum_of_window w (a := 1) pos (by intros; omega)

theorem next_minimum (w : a + 1 ∈ S) (lo : ∀ i ∈ S, a ≤ i) (gap : a ∉ S) :
    IsLeast S (a+1) := by
  refine minimum_of_window w lo ?_
  intro i h u
  exact (show i = a by omega).symm ▸ gap

/-- Enlarging the grammar transfers lower bounds in the reverse direction. -/
theorem lower_of_inclusion (h : S ⊆ T) (m : IsLeast T b) (w : k ∈ S) : b ≤ k :=
  m.2 (h w)

/-- To preserve a minimum on restriction it suffices to retain one optimum. -/
theorem restrict_iff (h : S ⊆ T) (m : IsLeast T b) : IsLeast S b ↔ b ∈ S :=
  ⟨fun s => s.1, fun w => ⟨w, fun _ => lower_of_inclusion h m⟩⟩

end ExpressionCost
