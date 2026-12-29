import Math.RationalExpressions.Grammar

/-! A rational expression can be replaced by one of the same cost whose
value is its absolute value and whose intermediate values are nonnegative.
This allows the five outputs of an unordered pair to be computed once. -/
set_option autoImplicit false

namespace RationalExpressions

/-- Two nonnegative inputs in either order. The absolute difference
chooses the order of subtraction, so it costs no additional leaves. -/
def MagnitudeOperation (x y t : ℚ) : Prop :=
  t = x+y ∨ t = |x-y| ∨ t = x*y ∨ (y ≠ 0 ∧ t = x/y) ∨ (x ≠ 0 ∧ t = y/x)

abbrev MagnitudeWrites (b : ℕ) :=
  ThreeFours.Graded.Build (fun k (x : ℚ) => k = 1 ∧ x = b) (fun _ _ => False)
    MagnitudeOperation

/-- The original rules with nonnegativity required at every binary node. -/
abbrev NonnegativeWrites (b : ℕ) :=
  ThreeFours.Graded.Build (fun k (x : ℚ) => k = 1 ∧ x = b) (fun _ _ => False)
    (fun x y t => 0 ≤ t ∧ Operation x y t)

variable {b k : ℕ} {x y t : ℚ}

private theorem abs_add_cases (x y : ℚ) :
    |x+y| = |x|+|y| ∨ |x+y| = abs (|x|-|y|) := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · left
    rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
  · right
    rw [abs_of_nonneg hx, abs_of_nonpos hy, sub_neg_eq_add]
  · right
    rw [abs_of_nonpos hx, abs_of_nonneg hy, show -x-y = -(x+y) by ring, abs_neg]
  · left
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy)]
    ring

theorem Operation.magnitude (h : Operation x y t) : MagnitudeOperation |x| |y| |t| := by
  rcases h with rfl | rfl | rfl | ⟨hn,rfl⟩
  · exact (abs_add_cases x y).imp_right Or.inl
  · have e := abs_add_cases x (-y)
    rw [abs_neg, ← sub_eq_add_neg] at e
    exact e.imp_right Or.inl
  · exact .inr (.inr (.inl (abs_mul x y)))
  · exact .inr (.inr (.inr (.inl ⟨abs_ne_zero.mpr hn, abs_div x y⟩)))

theorem Writes.magnitude (h : Writes b k x) : MagnitudeWrites b k |x| := by
  induction h with
  | lit h => exact .lit ⟨h.1, by rw [h.2, abs_of_nonneg (Nat.cast_nonneg _)]⟩
  | unary _ h => contradiction
  | binary _ _ op l r => exact .binary l r (Operation.magnitude op)

theorem NonnegativeWrites.nonneg (h : NonnegativeWrites b k x) : 0 ≤ x := by
  cases h with
  | lit h => exact h.2.symm ▸ Nat.cast_nonneg _
  | unary _ h => contradiction
  | binary _ _ op => exact op.1

theorem NonnegativeWrites.writes (h : NonnegativeWrites b k x) : Writes b k x := by
  induction h with
  | lit h => exact .lit h
  | unary _ h => contradiction
  | binary _ _ op l r => exact .binary l r op.2

/-- Realize all five outputs using the original operations. Swapping the
two subtrees preserves the total number of leaves. -/
theorem MagnitudeWrites.nonnegative (h : MagnitudeWrites b k x) :
    NonnegativeWrites b k x := by
  induction h with
  | lit h => exact .lit h
  | unary _ h => contradiction
  | @binary i j x y _ _ _ op l r =>
    have hx := NonnegativeWrites.nonneg l
    have hy := NonnegativeWrites.nonneg r
    rcases op with rfl | rfl | rfl | ⟨hn,rfl⟩ | ⟨hn,rfl⟩
    · exact .binary l r ⟨add_nonneg hx hy, .inl rfl⟩
    · rcases le_total y x with hxy | hxy
      · exact .binary l r ⟨abs_nonneg _, .inr (.inl (abs_of_nonneg (sub_nonneg.mpr hxy)))⟩
      · rw [Nat.add_comm, abs_sub_comm]
        exact .binary r l ⟨abs_nonneg _, .inr (.inl (abs_of_nonneg (sub_nonneg.mpr hxy)))⟩
    · exact .binary l r ⟨mul_nonneg hx hy, .inr (.inr (.inl rfl))⟩
    · exact .binary l r ⟨div_nonneg hx hy, .inr (.inr (.inr ⟨hn,rfl⟩))⟩
    · rw [Nat.add_comm]
      exact .binary r l ⟨div_nonneg hy hx, .inr (.inr (.inr ⟨hn,rfl⟩))⟩

theorem writes_iff_magnitude (hx : 0 ≤ x) : Writes b k x ↔ MagnitudeWrites b k x := by
  refine ⟨fun h => ?_, fun h => h.nonnegative.writes⟩
  simpa only [abs_of_nonneg hx] using h.magnitude

theorem writes_iff_nonnegative (hx : 0 ≤ x) : Writes b k x ↔ NonnegativeWrites b k x :=
  ⟨fun h => ((writes_iff_magnitude hx).mp h).nonnegative, NonnegativeWrites.writes⟩

end RationalExpressions
