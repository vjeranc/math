import Math.Knuth.Integer
import Mathlib.Logic.Relation

/-!
# Which starting numbers reach every positive integer?

The definition of Step follows OEIS A139003,
formalized for Left to Solve by Sudharsan Rajendiran.
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a139003.lean
-/

namespace OMA.S_oeis_a139003
open Relation OMA.S_oeis_a242465.OneFour

def Step (x y : ℕ) : Prop :=
  y = Nat.factorial x ∨ y = Nat.sqrt x

theorem fact (m : ℕ) : ReflTransGen Step m m.factorial :=
  .single (.inl rfl)

/-- Take one factorial followed by k integer square roots. -/
theorem block (m k n : ℕ)
    (h : n ^ (2 ^ k) ≤ m.factorial ∧ m.factorial < (n + 1) ^ (2 ^ k)) :
    ReflTransGen Step m n := by
  rw [← root_eq_iff.mpr h]
  clear h
  induction k with
  | zero => exact fact m
  | succ k ih => exact ih.tail (.inr rfl)

theorem from_four {n : ℕ} (h : Knuth.IntegerReachable n) :
    ReflTransGen Step 4 n := by
  induction h with
  | four => exact .refl
  | root _ ih => exact ih.tail (.inr rfl)
  | factorial _ ih => exact ih.tail (.inl rfl)

end OMA.S_oeis_a139003
