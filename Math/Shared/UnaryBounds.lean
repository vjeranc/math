import Math.Shared.Derangements

/-! SmallOutput outputs of the two integer operations shared by both expression grammars. -/
namespace ThreeFours.UnaryBounds

def SmallOutput (x : ℕ) : Prop := x ≤ 9 ∨ x = 24 ∨ x = 44

theorem factorial_ge_120 {n : ℕ} (h : 5 ≤ n) : 120 ≤ n.factorial :=
  (show 120 ≤ (5:ℕ).factorial by decide).trans (Nat.factorial_le h)

theorem derangement_ge_120 {n : ℕ} (h : 6 ≤ n) : 120 ≤ numDerangements n := by
  have := (show 720 ≤ (6:ℕ).factorial by decide).trans (Nat.factorial_le h)
  have := der_bounds (show 3 ≤ n by omega)
  omega

theorem small_factorial {n : ℕ} (h : n.factorial < 120) : SmallOutput n.factorial := by
  have hn : n < 5 := lt_of_not_ge fun g => h.not_ge (factorial_ge_120 g)
  interval_cases n <;> unfold SmallOutput <;> decide

theorem small_derangement {n : ℕ} (h : numDerangements n < 120) :
    SmallOutput (numDerangements n) := by
  have hn : n < 6 := lt_of_not_ge fun g => h.not_ge (derangement_ge_120 g)
  interval_cases n <;> unfold SmallOutput <;> decide

end ThreeFours.UnaryBounds
