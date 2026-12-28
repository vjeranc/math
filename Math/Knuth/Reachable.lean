import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Reachability and integer square roots.
The definition below is copied from the Left to Solve statement credited to @lwcfr.
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a242465.lean
No conjecture is imported as a theorem.
-/

namespace OMA.S_oeis_a242465

inductive Reachable : ℝ → Prop
  | four : Reachable 4
  | sqrt {x : ℝ} : Reachable x → Reachable (Real.sqrt x)
  | floor {x : ℝ} : Reachable x → Reachable (⌊x⌋ : ℝ)
  | factorial {n : ℕ} : Reachable (n : ℝ) → Reachable (n.factorial : ℝ)

namespace OneFour

/-- Apply the integer square root k times. -/
def root (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => (root m k).sqrt

theorem reach_root {m : ℕ} (hm : Reachable m) (k : ℕ) : Reachable (root m k) := by
  induction k with
  | zero => exact hm
  | succ k ih =>
    simpa only [root, Real.floor_real_sqrt_eq_nat_sqrt, Int.cast_natCast] using
      Reachable.floor (Reachable.sqrt ih)

theorem le_root {m k t : ℕ} : t ≤ root m k ↔ t ^ (2 ^ k) ≤ m := by
  induction k generalizing t with
  | zero => simp [root]
  | succ k ih =>
    rw [root, Nat.le_sqrt, ih, ← sq, pow_succ' 2 k, pow_mul]

theorem root_bounds (m k : ℕ) :
    root m k ^ (2 ^ k) ≤ m ∧ m < (root m k + 1) ^ (2 ^ k) :=
  ⟨le_root.mp le_rfl, lt_of_not_ge (fun h => (Nat.lt_irrefl _) (le_root.mpr h))⟩

/-- An exact test for the result of k successive integer square roots. -/
theorem root_eq_iff {m k n : ℕ} :
    root m k = n ↔ n ^ (2 ^ k) ≤ m ∧ m < (n + 1) ^ (2 ^ k) := by
  constructor
  · rintro rfl
    exact root_bounds m k
  · rintro ⟨lo, hi⟩
    have := le_root.mpr lo
    have h : ¬ n + 1 ≤ root m k := fun h => hi.not_ge (le_root.mp h)
    omega

theorem reach_band {n m k : ℕ} (hm : Reachable m)
    (lo : n ^ (2 ^ k) ≤ m) (hi : m < (n + 1) ^ (2 ^ k)) : Reachable n := by
  rw [← root_eq_iff.mpr ⟨lo, hi⟩]
  exact reach_root hm k

end OneFour
end OMA.S_oeis_a242465
