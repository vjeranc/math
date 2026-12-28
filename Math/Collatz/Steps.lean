-- Adapted from Left to Solve PR 368327 by @vjeranc and the A125731 statement
-- credited to @PieLord757. Reuse the same Step as the relaxed Collatz theorem.
-- See LICENSE and NOTICE in this directory.
import Math.Collatz.Relaxed

namespace RelaxedCollatz

/-- Values obtained from 1 after exactly k steps. -/
def layer : ℕ → Set ℕ
  | 0 => {1}
  | k + 1 => {y | ∃ x ∈ layer k, Step x y}

theorem reachable_iff {n : ℕ} : Reaches 1 n ↔ ∃ k, n ∈ layer k := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | @tail x y _ hs ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+1,x,hk,hs⟩
  rintro ⟨k,hk⟩
  induction k generalizing n with
  | zero =>
    change n = 1 at hk
    subst n
    exact .refl
  | succ k ih =>
    obtain ⟨x,hx,hs⟩ := hk
    exact (ih hx).tail hs

theorem from_one_iff {n : ℕ} : Reaches 1 n ↔ ¬ 3 ∣ n := by
  refine ⟨?_,fun h => reach 1 n (by decide) (by omega) h⟩
  intro h
  induction h with
  | refl => decide
  | @tail x y _ hs ih =>
    rcases hs with e | ⟨⟨k,hk⟩,e⟩ <;> omega

open Classical in
/-- Minimum step count with -1 for unreachable inputs, as in A125731. -/
noncomputable def steps (n : ℕ) : ℤ :=
  if h : ∃ k : ℕ, n ∈ layer k then (Nat.find h : ℤ) else -1

theorem a125731 (n : ℕ) (hn : 1 ≤ n) (hu : ¬ 3 ∣ n) : 0 ≤ steps n := by
  have h := reachable_iff.mp (reach 1 n (by decide) hn hu)
  unfold steps
  rw [dite_eq_left h]
  exact Int.natCast_nonneg _

theorem unreachable (n : ℕ) (h : 3 ∣ n) : steps n = -1 := by
  unfold steps
  rw [dite_eq_right (fun p => (from_one_iff.mp (reachable_iff.mpr p)) h)]

end RelaxedCollatz
