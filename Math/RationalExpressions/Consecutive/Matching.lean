import Math.RationalExpressions.Consecutive.DisjointDifferences

/-! Sharp product bounds when each matched difference may be replaced by two. -/
set_option autoImplicit false
namespace RationalExpressions.DisjointDifferences
open Finset

variable {k r m : ℕ}

/-- A pair of adjacent shifts may contribute two instead of its length one. -/
def paddedProduct (D : DisjointDifferences k r) : ℕ :=
  ∏ i, max 2 (D.length i)

/-- Bernoulli's inequality at `-1/n`, with denominators cleared. -/
private theorem bernoulli (n a : ℕ) (h : a ≤ n) :
    (n-a) * n^a ≤ n * (n-1)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_succ, ← mul_assoc n]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (ih (by omega)))
    have hstep : (n-(a+1)) * n ≤ (n-a) * (n-1) := by
      rw [show n - (a+1) = n-a-1 by omega, Nat.sub_mul, Nat.mul_sub]
      simp only [one_mul, mul_one]
      omega
    simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_right (n^a) hstep

/-- Adding one genuine pair more than compensates for a factor of two. -/
private theorem double_lt_next (hk : 4 ≤ k) (h : 2*(r+1) < k) :
    (k-r)^r * 2 < (k-(r+1))^(r+1) := by
  let n := k-r
  have hn : 4 ≤ n := by unfold n; omega
  have hr : r+3 ≤ n := by unfold n; omega
  rw [show k-(r+1) = n-1 by omega, pow_succ]
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc
    _ = (n*2) * n^r := by change n * (n^r * 2) = _; ring
    _ < ((n-r) * (n-1)) * n^r := by
      apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (by omega) _)
      exact lt_of_lt_of_le (by omega : n*2 < 3*(n-1))
        (Nat.mul_le_mul_right _ (by omega))
    _ = ((n-r) * n^r) * (n-1) := by ring
    _ ≤ _ := by
      rw [← mul_assoc n]
      exact Nat.mul_le_mul_right _ (bernoulli n r (by omega))

private theorem padded_lt_of_fewer (hk : 4 ≤ k) (hm : 2*m < k) (hr : r < m) :
    (k-r)^r * 2^(m-r) < (k-m)^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [show m+1-r = m-r+1 by omega, pow_succ, ← mul_assoc]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right 2 ?_) (double_lt_next hk hm)
    rcases (show r ≤ m by omega).eq_or_lt with rfl | lt
    · simp
    · exact (ih (by omega) lt).le

/-- Restricting to any subset of the pairs preserves disjointness. -/
theorem subproduct_le (D : DisjointDifferences k r) (s : Finset (Fin r)) :
    ∏ i ∈ s, D.length i ≤ (k - s.card)^s.card := by
  let e := (s.orderEmbOfFin rfl).toEmbedding
  let E : DisjointDifferences k s.card :=
    ⟨e.trans D.left, e.trans D.right, fun i => D.lt (e i),
      fun i j => D.separate (e i) (e j)⟩
  have he : univ.map e = s := s.map_orderEmbOfFin_univ rfl
  calc
    _ = ∏ i ∈ univ.map e, D.length i := by rw [he]
    _ = E.product := prod_map _ _ _
    _ ≤ _ := E.product_le

/-- If the padded product is extremal, all pairs are genuine and their count is maximal. -/
private theorem padded_cases (D : DisjointDifferences k r) (hk : 4 ≤ k)
    (hm : 2*m < k) (hr : r ≤ m) :
    D.paddedProduct < (k-m)^m ∨ (r = m ∧ D.paddedProduct = D.product) := by
  let s := univ.filter (fun i => 2 ≤ D.length i)
  have hs : s.card ≤ r := by simpa using card_le_univ s
  rcases (hs.trans hr).eq_or_lt with he | lt
  · have hu : s = univ := eq_univ_of_card s (by simp; omega)
    refine Or.inr ⟨by omega, prod_congr rfl fun i _ => max_eq_right ?_⟩
    exact (mem_filter.mp (show i ∈ s by simp [hu])).2
  left
  calc
    D.paddedProduct = (∏ i ∈ s, D.length i) * 2^(r-s.card) := by
      unfold paddedProduct
      rw [← prod_mul_prod_compl s]
      congr 1
      · exact prod_congr rfl fun i hi => max_eq_right (mem_filter.mp hi).2
      · calc
          _ = ∏ _i ∈ sᶜ, (2 : ℕ) := by
            refine prod_congr rfl fun i hi => max_eq_left ?_
            exact le_of_not_ge fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h⟩)
          _ = _ := by simp [card_compl]
    _ ≤ (k-s.card)^s.card * 2^(m-s.card) :=
      Nat.mul_le_mul (D.subproduct_le s) (Nat.pow_le_pow_right (by decide) (by omega))
    _ < _ := padded_lt_of_fewer hk hm lt

/-- Once a small shift is unused, moving a later left endpoint to it
strictly increases a genuine product. -/
theorem product_lt_of_unused (D : DisjointDifferences k r) {j : Fin k}
    (hj : ∀ i, j ≠ D.left i ∧ j ≠ D.right i) (hjr : j.val < r) :
    D.product < (k-r)^r := by
  obtain ⟨a, ha⟩ : ∃ a, j < D.left a := by
    by_contra! h
    let f : Fin r → Fin j.val := fun i => ⟨(D.left i).val, (h i).lt_of_ne (hj i).1.symm⟩
    have inj : Function.Injective f := fun _ _ he =>
      D.left.injective (Fin.ext (congrArg (fun z : Fin j.val => z.val) he))
    have := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at this
    omega
  let f : Fin r → Fin k := fun i => if i = a then j else D.left i
  have inj : Function.Injective f := by
    intro i l he
    unfold f at he
    split_ifs at he with hi hl hl
    · exact hi.trans hl.symm
    · exact ((hj l).1 he).elim
    · exact ((hj i).1 he.symm).elim
    · exact D.left.injective he
  let E : DisjointDifferences k r := {
    left := ⟨f, inj⟩
    right := D.right
    lt := by
      intro i
      change f i < D.right i
      by_cases hi : i = a
      · subst i; simpa [f] using ha.trans (D.lt a)
      · simpa [f, hi] using D.lt i
    separate := by
      intro i l
      change f i ≠ D.right l
      unfold f
      split
      · exact (hj l).2
      · exact D.separate i l }
  refine lt_of_lt_of_le ?_ E.product_le
  have rest : ∏ i ∈ univ.erase a, D.length i = ∏ i ∈ univ.erase a, E.length i := by
    refine prod_congr rfl fun i hi => ?_
    change _ = (D.right i).val - (f i).val
    simp [length, f, (mem_erase.mp hi).1]
  unfold product
  rw [← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase _ E.length (mem_univ a), ← rest]
  refine Nat.mul_lt_mul_of_pos_right ?_ (prod_pos fun i _ => D.length_pos i)
  change (D.right a).val - (D.left a).val < (D.right a).val - (f a).val
  have := D.lt a
  simp only [f, ite_true]
  omega

theorem paddedProduct_le (D : DisjointDifferences k r) (hk : 4 ≤ k)
    (hm : 2*m < k) (hr : r ≤ m) : D.paddedProduct ≤ (k-m)^m := by
  rcases D.padded_cases hk hm hr with h | ⟨rfl, e⟩
  · exact h.le
  · rw [e]; exact D.product_le

theorem paddedProduct_lt (D : DisjointDifferences k r) (hk : 4 ≤ k)
    (hm : 2*m < k) (hr : r ≤ m) {j : Fin k}
    (hj : ∀ i, j ≠ D.left i ∧ j ≠ D.right i) (hjm : j.val < m) :
    D.paddedProduct < (k-m)^m := by
  rcases D.padded_cases hk hm hr with h | ⟨rfl, e⟩
  · exact h
  · rw [e]; exact D.product_lt_of_unused hj hjm

end RationalExpressions.DisjointDifferences
