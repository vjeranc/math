-- Adapted from @vjeranc’s Left to Solve proofs of A125731 and A166549, Apache 2.0.
-- See ../Collatz/LICENSE and ../Collatz/NOTICE.

/-! Check a bounded predicate without constructing a list of indices.
The staircase and the ordinary Collatz halving count use this same
kernel computation with different predicates. -/

namespace FiniteRange

/-- Test the indices below `n` in descending order. -/
def all (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && all f n

/-- Extract any one of the checked cases. -/
theorem all_spec {f : Nat → Bool} {n i : Nat} (h : all f n = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [all, Bool.and_eq_true] at h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl he => exact he.symm ▸ h.1
    | inr hl => exact ih h.2 hl

end FiniteRange
