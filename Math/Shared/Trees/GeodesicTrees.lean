import Mathlib

/-! An operation-independent class with an exact answer on every binary
tree. A leaf pays for one move of length at most r. A branch concatenates.
The hypothesis is the segment property of a geodesic metric space. -/
namespace TreeCost
noncomputable section
set_option autoImplicit false

inductive Shape where
  | leaf
  | fork : Shape → Shape → Shape

def leaves : Shape → ℕ
  | .leaf => 1
  | .fork l r => leaves l + leaves r

variable {X : Type*} [MetricSpace X]

def Segment (X : Type*) [MetricSpace X] : Prop :=
  ∀ (x y : X) (s : ℝ), 0 ≤ s → s ≤ dist x y →
    ∃ z : X, dist x z = s ∧ dist z y = dist x y - s

def path (r : ℝ) : Shape → X → X → Prop
  | .leaf, x, y => dist x y ≤ r
  | .fork l t, x, y => ∃ z, path r l x z ∧ path r t z y

theorem any_shape (seg : Segment X) {r : ℝ} (hr : 0 ≤ r)
    (s : Shape) (x y : X) : path r s x y ↔ dist x y ≤ (leaves s : ℝ)*r := by
  induction s generalizing x y with
  | leaf => simp [path,leaves]
  | fork l t a b =>
    simp only [path,leaves,Nat.cast_add,add_mul,a,b]
    constructor
    · rintro ⟨z,u,v⟩
      exact (dist_triangle x z y).trans (add_le_add u v)
    · intro h
      by_cases small : dist x y ≤ (leaves l : ℝ)*r
      · exact ⟨y,small,by rw [dist_self]; positivity⟩
      · obtain ⟨z,hz,zy⟩ := seg x y ((leaves l : ℝ)*r) (by positivity) (le_of_not_ge small)
        exact ⟨z,hz.le,by linarith⟩

def comb : ℕ → Shape
  | 0 => .leaf
  | n+1 => .fork .leaf (comb n)

theorem comb_size (n : ℕ) : leaves (comb n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [comb,leaves,ih]; omega

/-- Attainability at each positive cost, with no bound on branching depth. -/
theorem budget (seg : Segment X) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (x y : X) :
    (∃ s, leaves s = n+1 ∧ path r s x y) ↔ dist x y ≤ ((n+1 : ℕ) : ℝ)*r := by
  constructor
  · rintro ⟨s,e,w⟩
    rw [← e]
    exact (any_shape seg hr s x y).mp w
  · intro h
    exact ⟨comb n,comb_size n,(any_shape seg hr _ _ _).mpr (by rwa [comb_size])⟩

end
end TreeCost
