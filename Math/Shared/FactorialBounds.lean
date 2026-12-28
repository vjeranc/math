import Mathlib.Data.Nat.Factorial.Basic

/-- Each of the next k factors is at least j. -/
theorem Nat.factorial_mul_self_pow_le_factorial_add (j k : ℕ) :
    j.factorial * j ^ k ≤ (j + k).factorial :=
  Nat.le_trans (Nat.mul_le_mul_left j.factorial (Nat.pow_le_pow_left (Nat.le_succ j) k))
    Nat.factorial_mul_pow_le_factorial
