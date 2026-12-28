import Proofs.Knuth.UniversalStarts.Statement
import Proofs.Knuth.FromThree.Proof
import Mathlib.Tactic.IntervalCases

namespace OMA.S_oeis_a139003
open Relation

private theorem small (a : ℕ) (lo : 3 ≤ a) (hi : a < 9) : ReflTransGen Step a 4 := by
  have h3 := main 4 (by decide)
  have h8 := (block 8 3 3 (by decide)).trans h3
  have h7 := (block 7 2 8 (by decide)).trans h8
  interval_cases a
  · exact h3
  · exact .refl
  · exact five_to_four
  · exact six_to_four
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

end OMA.S_oeis_a139003

namespace Proofs.Knuth.UniversalStarts

theorem proof : Statement := OMA.S_oeis_a139003.universal_iff

end Proofs.Knuth.UniversalStarts

/-- The universal starting values for the integer rules are precisely those at least 3. -/
alias Knuth.universal_start_iff := OMA.S_oeis_a139003.universal_iff
