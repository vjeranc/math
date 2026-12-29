import Math.RationalExpressions.Consecutive.Stabilization
import Math.RationalExpressions.Consecutive.DifferenceExpression

/-! Sums of disjoint positive differences cover the interval from one
through the integer part of the quarter square of the window width. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive

variable {k t : ℕ}

/-- The outermost pair contributes `k-1`. Every larger target reduces to
a positive target on the interior window. Keeping the start arbitrary lets
the recursive construction use the original labels without renumbering. -/
theorem DifferenceExpression.interval (start : ℕ) (ht : 0 < t) (h : t ≤ k*k/4) :
    ∃ w : DifferenceExpression, w.result = t ∧ w.tree.labels.Nodup ∧
      ∀ i ∈ w.tree.labels, start ≤ i ∧ i < start+k := by
  induction k using Nat.strong_induction_on generalizing t start with
  | h k ih =>
    by_cases small : t < k
    · refine ⟨.d (start+t) start, ?_, ?_, ?_⟩
      · simp [result]
      · simp [tree, Tree.labels, ht.ne']
      · simp [tree, Tree.labels, or_imp, forall_and]
        omega
    obtain _ | _ | n := k
    · simp at h; omega
    · simp at h; omega
    have split : (n+2)*(n+2) = n*n + 4*(n+1) := by ring
    rw [split] at h
    obtain ⟨w, hw, hn, hb⟩ := ih n (by omega) (t := t-(n+1)) (start+1)
      (by omega) (by omega)
    refine ⟨.add (.d (start+n+1) start) w, ?_, ?_, ?_⟩
    · simp only [result, hw]
      omega
    · have low : start ∉ w.tree.labels := by intro hi; have := hb _ hi; omega
      have high : start+n+1 ∉ w.tree.labels := by intro hi; have := hb _ hi; omega
      simp [tree, Tree.labels, hn, low, high]
      omega
    · intro i hi
      simp only [tree, Tree.labels, List.mem_append, List.mem_singleton] at hi
      rcases hi with (rfl | rfl) | hi
      · omega
      · omega
      · have := hb _ hi
        omega

/-- Uniform coverage, including zero, in every window of width at least four. -/
theorem hits_of_le_quarter_square (hk : 4 ≤ k) (ht : t ≤ k*k/4) (x : ℕ) :
    Hits k x t := by
  rcases Nat.eq_zero_or_pos t with rfl | pos
  · exact hits_zero hk x
  obtain ⟨w, hw, hn, hb⟩ := DifferenceExpression.interval 0 pos ht
  exact ⟨w.tree, ⟨hn, fun i hi => by simpa using (hb i hi).2⟩,
    by simp [DifferenceExpression.value, hw]⟩

theorem constant_of_le_quarter_square (hk : 4 ≤ k) (ht : t ≤ k*k/4) :
    Constant k t := by
  obtain ⟨x, hx⟩ := (eventually_hits k t).exists
  exact hx.mp (hits_of_le_quarter_square hk ht x)

/-- Every missing identity lies strictly above the interval of sums of differences. -/
theorem quarter_square_lt_of_not_constant (hk : 4 ≤ k) (ht : ¬ Constant k t) :
    k*k/4 < t :=
  lt_of_not_ge fun h => ht (constant_of_le_quarter_square hk h)

end RationalExpressions.Consecutive
