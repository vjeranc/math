import Math.RationalExpressions.Consecutive.DisjointDifferences

/-! A constant difference of products of consecutive shifts is bounded by
a product of differences using the same shifts, paired by a permutation. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive
open Finset
variable {k n : ℕ} {c : ℤ}

/-- The cyclic diagonals partition the matrix. If every row has product `b`,
at least one such diagonal has product at least `b`. -/
theorem exists_matching_of_row_products [NeZero n] (w : Fin n → Fin n → ℕ) {b : ℕ}
    (rows : ∀ i, ∏ j, w i j = b) :
    ∃ σ : Equiv.Perm (Fin n), b ≤ ∏ i, w i (σ i) := by
  let f (s : Fin n) := ∏ i, w i (i + s)
  have total : ∏ s, f s = b^n := by
    unfold f
    rw [prod_comm]
    have row (i : Fin n) : ∏ s, w i (i+s) = b :=
      (Equiv.prod_comp (Equiv.addLeft i) (w i)).trans (rows i)
    simp [row]
  obtain ⟨s, _, hs⟩ := exists_max_image univ f univ_nonempty
  refine ⟨Equiv.addRight s, (Nat.pow_le_pow_iff_left (NeZero.ne n)).mp ?_⟩
  have bound : ∏ x, f x ≤ ∏ _x : Fin n, f s := prod_le_prod hs
  rw [total, prod_const, card_univ, Fintype.card_fin] at bound
  exact bound

/-- At `x = -A i` the first product vanishes. Taking absolute values
identifies the product of every row of the distance matrix. -/
theorem constantProduct_matching (A B : Fin n ↪ Fin k)
    (h : ∀ x : ℤ, (∏ i, (x + (A i).val)) - (∏ i, (x + (B i).val)) = c) :
    ∃ σ : Equiv.Perm (Fin n), c.natAbs ≤ ∏ i, Nat.dist (A i).val (B (σ i)).val := by
  by_cases hn : n = 0
  · subst n
    have hc : c = 0 := by simpa using (h 0).symm
    exact ⟨Equiv.refl _, by simp [hc]⟩
  let : NeZero n := ⟨hn⟩
  apply exists_matching_of_row_products (fun i j => Nat.dist (A i).val (B j).val)
  intro i
  have hi := h (-(A i).val : ℤ)
  rw [prod_eq_zero (mem_univ i) (by simp), zero_sub] at hi
  rw [← hi, Int.natAbs_neg]
  change _ = Int.natAbsHom (∏ j, (-((A i).val : ℤ) + (B j).val))
  rw [map_prod]
  refine prod_congr rfl fun j _ => ?_
  change Nat.dist _ _ = Int.natAbs _
  unfold Nat.dist
  omega

private theorem index_eq (A B : Fin n ↪ Fin k) (hAB : ∀ i j, A i ≠ B j)
    {i j : Fin n} {a b : Fin k} (ha : a = A i ∨ a = B i) (hb : b = A j ∨ b = B j)
    (h : a = b) : i = j := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact A.injective h
  · exact (hAB i j h).elim
  · exact (hAB j i h.symm).elim
  · exact B.injective h

/-- Orient each matched pair from the smaller shift to the larger one. -/
def orientPairs (A B : Fin n ↪ Fin k) (hAB : ∀ i j, A i ≠ B j) :
    DisjointDifferences k n where
  left := ⟨fun i => min (A i) (B i), fun _ _ =>
    index_eq A B hAB (min_choice _ _) (min_choice _ _)⟩
  right := ⟨fun i => max (A i) (B i), fun _ _ =>
    index_eq A B hAB (max_choice _ _) (max_choice _ _)⟩
  lt i := min_lt_max.mpr (hAB i i)
  separate i j h := by
    have e : i = j := index_eq A B hAB (min_choice _ _) (max_choice _ _) h
    subst j
    exact (min_lt_max.mpr (hAB i i)).ne h

theorem orientPairs_spec (A B : Fin n ↪ Fin k) (hAB : ∀ i j, A i ≠ B j) (i : Fin n) :
    ((orientPairs A B hAB).left i = A i ∧ (orientPairs A B hAB).right i = B i) ∨
    ((orientPairs A B hAB).left i = B i ∧ (orientPairs A B hAB).right i = A i) := by
  rcases le_total (A i) (B i) with h | h
  · exact Or.inl ⟨min_eq_left h, max_eq_right h⟩
  · exact Or.inr ⟨min_eq_right h, max_eq_left h⟩

theorem orientPairs_length (A B : Fin n ↪ Fin k) (hAB : ∀ i j, A i ≠ B j) (i : Fin n) :
    (orientPairs A B hAB).length i = Nat.dist (A i).val (B i).val := by
  rw [Nat.dist_eq_max_sub_min]
  rfl

/-- The matching uses all the original shifts, exactly once each. -/
theorem constantProduct_disjoint (A B : Fin n ↪ Fin k) (hAB : ∀ i j, A i ≠ B j)
    (h : ∀ x : ℤ, (∏ i, (x + (A i).val)) - (∏ i, (x + (B i).val)) = c) :
    ∃ σ : Equiv.Perm (Fin n), ∃ D : DisjointDifferences k n,
      c.natAbs ≤ D.product ∧ ∀ i,
        (D.left i = A i ∧ D.right i = B (σ i)) ∨
        (D.left i = B (σ i) ∧ D.right i = A i) := by
  obtain ⟨σ, hσ⟩ := constantProduct_matching A B h
  let B' := σ.toEmbedding.trans B
  have sep : ∀ i j, A i ≠ B' j := fun i j => hAB i (σ j)
  refine ⟨σ, orientPairs A B' sep, ?_, orientPairs_spec A B' sep⟩
  simp only [DisjointDifferences.product, orientPairs_length]
  exact hσ

end RationalExpressions.Consecutive
