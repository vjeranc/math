import Math.Knuth.Conclusion

/-! On natural number targets the two formulations agree. Rounding
after each square root does not cost any reachable integers. -/
namespace Knuth
open OMA.S_oeis_a242465

inductive IntegerReachable : ℕ → Prop
  | four : IntegerReachable 4
  | root {n : ℕ} : IntegerReachable n → IntegerReachable n.sqrt
  | factorial {n : ℕ} : IntegerReachable n → IntegerReachable n.factorial

private theorem floor_sqrt {x : ℝ} (hx : 0 ≤ x) :
    ⌊Real.sqrt x⌋₊ = Nat.sqrt ⌊x⌋₊ := by
  apply eq_of_forall_le_iff
  intro n
  rw [Nat.le_floor_iff (Real.sqrt_nonneg _),Real.le_sqrt (Nat.cast_nonneg _) hx,
    Nat.le_sqrt,Nat.le_floor_iff hx,Nat.cast_mul,sq]

theorem round_reachable {x : ℝ} (h : Reachable x) :
    0 ≤ x ∧ IntegerReachable ⌊x⌋₊ := by
  induction h with
  | four => exact ⟨by norm_num,by simpa using IntegerReachable.four⟩
  | sqrt _ ih => exact ⟨Real.sqrt_nonneg _,by rw [floor_sqrt ih.1]; exact .root ih.2⟩
  | floor _ ih =>
    rw [← Int.natCast_floor_eq_floor ih.1,Int.cast_natCast,Nat.floor_natCast]
    exact ⟨Nat.cast_nonneg _,ih.2⟩
  | factorial _ ih =>
    rw [Nat.floor_natCast] at ih ⊢
    exact ⟨Nat.cast_nonneg _,.factorial ih.2⟩

theorem integer_iff (n : ℕ) : IntegerReachable n ↔ Reachable (n:ℝ) := by
  constructor
  · intro hn
    induction hn with
    | four => simpa using Reachable.four
    | root _ ih => exact OneFour.reach_root ih 1
    | factorial _ ih => exact Reachable.factorial ih
  intro hn
  simpa only [Nat.floor_natCast] using (round_reachable hn).2

/-- The version using factorial and integer square root alone. -/
theorem integer_universal (n : ℕ) (hn : 0 < n) : IntegerReachable n :=
  (integer_iff n).mpr (OMA.S_oeis_a242465.main n hn)

end Knuth
