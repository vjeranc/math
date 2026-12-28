import Math.Knuth.Integer

/-!
# Which starting numbers reach every positive integer?

The definition of Step and the statement of main follow OEIS A139003,
formalized for Left to Solve by Sudharsan Rajendiran.
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a139003.lean
-/

namespace OMA.S_oeis_a139003
open Relation OMA.S_oeis_a242465.OneFour

def Step (x y : ℕ) : Prop :=
  y = Nat.factorial x ∨ y = Nat.sqrt x

private theorem fact (m : ℕ) : ReflTransGen Step m m.factorial :=
  .single (.inl rfl)

/-- Take one factorial followed by k integer square roots. -/
private theorem block (m k n : ℕ)
    (h : n ^ (2 ^ k) ≤ m.factorial ∧ m.factorial < (n + 1) ^ (2 ^ k)) :
    ReflTransGen Step m n := by
  have he : root m.factorial k = n := by
    have lo : n ≤ root m.factorial k := le_root.mpr h.1
    have hi : ¬ n + 1 ≤ root m.factorial k := fun ht => h.2.not_ge (le_root.mp ht)
    omega
  rw [← he]
  clear h he
  induction k with
  | zero => exact fact m
  | succ k ih => exact ih.tail (.inr rfl)

private theorem small (a : ℕ) (lo : 3 ≤ a) (hi : a < 9) : ReflTransGen Step a 4 := by
  have h5 : ReflTransGen Step 5 4 :=
    (fact 5).trans ((block 120 7 35 (by decide)).trans (block 35 6 4 (by decide)))
  have h6 := (block 6 2 5 (by decide)).trans h5
  have h3 := (fact 3).trans h6
  have h8 := (block 8 3 3 (by decide)).trans h3
  have h7 := (block 7 2 8 (by decide)).trans h8
  interval_cases a
  · exact h3
  · exact .refl
  · exact h5
  · exact h6
  · exact h7
  · exact h8

/-- Above 8 the integer square root decreases the input and stays at least 3. -/
theorem reaches_four (a : ℕ) (ha : 3 ≤ a) : ReflTransGen Step a 4 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a < 9
    · exact small a ha h
    have h3 : 3 ≤ a.sqrt := Nat.le_sqrt.mpr (by omega)
    exact .head (.inr rfl) (ih a.sqrt (Nat.sqrt_lt_self (by omega)) h3)

private theorem from_four {n : ℕ} (h : Knuth.IntegerReachable n) :
    ReflTransGen Step 4 n := by
  induction h with
  | four => exact .refl
  | root _ ih => exact ih.tail (.inr rfl)
  | factorial _ ih => exact ih.tail (.inl rfl)

theorem universal_iff (a : ℕ) :
    (∀ n : ℕ, 0 < n → ReflTransGen Step a n) ↔ 3 ≤ a := by
  constructor
  · intro hall
    by_contra! h
    have closed : ∀ n : ℕ, ReflTransGen Step a n → n < 3 := by
      intro n hn
      induction hn with
      | refl => exact h
      | @tail x y _ hs ih =>
        rcases hs with rfl | rfl
        · interval_cases x <;> decide
        · exact lt_of_le_of_lt (Nat.sqrt_le_self x) ih
    exact (Nat.lt_irrefl 3) (closed 3 (hall 3 (by decide)))
  · intro ha n hn
    exact (reaches_four a ha).trans (from_four (Knuth.integer_universal n hn))

/-- Every positive integer is reachable from a single 3. -/
theorem main : ∀ n : ℕ, 0 < n → Relation.ReflTransGen Step 3 n :=
  (universal_iff 3).mpr le_rfl

end OMA.S_oeis_a139003
