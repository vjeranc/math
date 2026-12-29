import Math.RationalExpressions.Consecutive.Grammar
import Math.RationalExpressions.Consecutive.DisjointDifferences

/-! A lower bound on the permanent cutoff for a gap in a consecutive window. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive

variable {k m t : ℕ}

/-- Start at shift `j` and divide by each indicated difference.
An empty list uses only the numerator, so the tree needs no unit literal. -/
def Tree.divideByDifferences (D : DisjointDifferences k m) (j : Fin k) :
    List (Fin m) → Tree
  | [] => .lit j.val
  | i :: is => .bin .div (divideByDifferences D j is)
      (.bin .sub (.lit (D.right i).val) (.lit (D.left i).val))

variable (D : DisjointDifferences k m) (j : Fin k)

private theorem avoids_unused (hj : ∀ i, j ≠ D.left i ∧ j ≠ D.right i)
    (i : Fin m) (is : List (Fin m)) (hi : i ∉ is) :
    (D.left i).val ∉ (Tree.divideByDifferences D j is).labels ∧
    (D.right i).val ∉ (Tree.divideByDifferences D j is).labels := by
  induction is with
  | nil =>
    simp [Tree.divideByDifferences, Tree.labels, Fin.val_inj, Ne.symm (hj i).1, Ne.symm (hj i).2]
  | cons a is ih =>
    simp only [List.mem_cons, not_or] at hi
    obtain ⟨hne, hrest⟩ := hi
    obtain ⟨hl, hr⟩ := ih hrest
    simp [Tree.divideByDifferences, Tree.labels, Fin.val_inj, hl, hr, D.separate i a,
      Ne.symm (D.separate a i), hne]

theorem Tree.divideByDifferences_allowed (hj : ∀ i, j ≠ D.left i ∧ j ≠ D.right i)
    (is : List (Fin m)) (hs : is.Nodup) :
    (Tree.divideByDifferences D j is).allowed k := by
  induction is with
  | nil => simp [Tree.divideByDifferences, Tree.allowed, Tree.labels]
  | cons i is ih =>
    obtain ⟨hi, hrest⟩ := List.nodup_cons.mp hs
    obtain ⟨hn, hb⟩ := ih hrest
    obtain ⟨hl, hr⟩ := avoids_unused D j hj i is hi
    constructor
    · rw [Tree.divideByDifferences, Tree.labels, List.nodup_append_comm]
      simp [Tree.labels, Fin.val_inj, hn, hl, hr, Ne.symm (D.separate i i)]
    · simpa [Tree.divideByDifferences, Tree.labels, or_imp, forall_and] using hb

theorem Tree.divideByDifferences_value (x : ℕ) (is : List (Fin m)) :
    (Tree.divideByDifferences D j is).value x =
      some (((x : ℚ) + j.val) / ((is.map D.length).prod : ℚ)) := by
  induction is with
  | nil => simp [Tree.divideByDifferences, Tree.value]
  | cons i is ih =>
    have diff : (x : ℚ) + (D.right i).val - (x + (D.left i).val) = (D.length i : ℚ) := by
      rw [add_sub_add_left_eq_sub, DisjointDifferences.length, Nat.cast_sub (D.lt i).le]
    have hn : (D.length i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (D.length_pos i).ne'
    simp [Tree.divideByDifferences, Tree.value, ih, Op.apply, diff, hn, div_div, mul_comm]

/-- Every family of disjoint differences gives a hit whenever an unused input
is exactly the target times the product of those differences. -/
theorem hits_of_differences (hj : ∀ i, j ≠ D.left i ∧ j ≠ D.right i)
    {x : ℕ} (h : x + j.val = t * D.product) : Hits k x t := by
  refine ⟨Tree.divideByDifferences D j (List.finRange m),
    Tree.divideByDifferences_allowed D j hj _ (List.nodup_finRange m), ?_⟩
  have hn : (D.product : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun i _ => (D.length_pos i).ne')
  rw [Tree.divideByDifferences_value, ← List.prod_toFinset _ (List.nodup_finRange m),
    List.toFinset_finRange, ← Nat.cast_add, h, Nat.cast_mul]
  exact congrArg some (mul_div_cancel_right₀ _ hn)

/-- The first and last `m` shifts give `m` differences of length `k-m`.
The middle shift `m` remains free for the numerator. -/
theorem lastWitness (hm : 2*m < k) (ht : m ≤ t * (k-m)^m) :
    Hits k (t * (k-m)^m - m) t := by
  apply hits_of_differences (DisjointDifferences.parallel hm.le) ⟨m, by omega⟩
  · intro i
    change (⟨m, _⟩ : Fin k) ≠ ⟨i.val, _⟩ ∧ (⟨m, _⟩ : Fin k) ≠ ⟨i.val + (k-m), _⟩
    simp only [ne_eq, Fin.mk.injEq]
    omega
  · simpa using Nat.sub_add_cancel ht

/-- A permanent first gap cannot begin before or at the parallel-pair witness.
If the subtraction truncates to zero, the target itself is an available literal. -/
theorem lastWitness_lt_cutoff {C : ℕ} (hm : 2*m < k)
    (hC : ∀ x ≥ C, Gap k x t) : t * (k-m)^m - m < C := by
  refine lt_of_not_ge fun h => (hC _ h).1 ?_
  by_cases ht : m ≤ t * (k-m)^m
  · exact lastWitness hm ht
  have hd : 0 < k-m := by omega
  have hle : t ≤ t * (k-m)^m := Nat.le_mul_of_pos_right _ (pow_pos hd _)
  rw [Nat.sub_eq_zero_of_le (by omega : t * (k-m)^m ≤ m)]
  exact ⟨.lit t, by simp [Tree.allowed, Tree.labels, show t < k by omega],
    by simp [Tree.value]⟩

end RationalExpressions.Consecutive
