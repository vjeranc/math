import Math.RationalExpressions.Grammar
import Math.RationalExpressions.Consecutive.Cutoff
import Math.RationalExpressions.Consecutive.Matching
import Math.RationalExpressions.Consecutive.Interval

/-! Sharp exclusion when one input varies and all other operands are
constant blocks. A block can have poles. All claims concern defined values. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive

variable {a b e : Tree} {op : Op} {x y j A B k r t : ℕ} {u v w : ℚ}

private theorem split_value (h : (Tree.bin op a b).value x = some v) :
    ∃ p q, a.value x = some p ∧ b.value x = some q ∧ op.apply p q = some v := by
  cases ha : a.value x <;> cases hb : b.value x <;> simp [Tree.value, ha, hb] at h ⊢
  exact h

private theorem to_operation (h : op.apply u v = some w) : Operation u v w := by
  cases op with
  | add => exact .inl (Option.some.inj h).symm
  | sub => exact .inr (.inl (Option.some.inj h).symm)
  | mul => exact .inr (.inr (.inl (Option.some.inj h).symm))
  | div =>
    by_cases hz : v = 0
    · simp [Op.apply, hz] at h
    · exact .inr (.inr (.inr ⟨hz, (Option.some.inj (by simpa [Op.apply, hz] using h :
        some (u/v) = some w)).symm⟩))

/-- The block takes a single value wherever defined. Its numerator has
absolute value at most B and its denominator has absolute value at most B/2. -/
def Tree.Fixed (e : Tree) (B : ℕ) : Prop :=
  ∀ ⦃x y : ℕ⦄ ⦃v w : ℚ⦄, e.value x = some v → e.value y = some w →
    v = w ∧ FractionHeight 2 B v

theorem Tree.Fixed.combine (ha : a.Fixed A) (hb : b.Fixed B) (op : Op) :
    (bin op a b).Fixed (A * B) := by
  intro x y v w h h'
  obtain ⟨p,q,hp,hq,hv⟩ := split_value h
  obtain ⟨p',q',hp',hq',hw⟩ := split_value h'
  obtain ⟨rfl, hl⟩ := ha hp hp'
  obtain ⟨rfl, hr⟩ := hb hq hq'
  rw [Nat.cast_mul]
  exact ⟨Option.some.inj (hv.symm.trans hw), hl.combine (by decide) hr (to_operation hv)⟩

theorem Tree.Fixed.difference (i j : ℕ) :
    (bin .sub (.lit i) (.lit j)).Fixed (max 2 (Nat.dist i j)) := by
  intro x y v w h h'
  simp [value, Op.apply] at h h'
  subst v w
  refine ⟨by ring, (i : ℤ)-j, 1, one_ne_zero, by push_cast; ring, ?_, by simp⟩
  rw [Nat.cast_max, abs_le]
  unfold Nat.dist
  omega

/-- One literal remains after contracting fixed siblings on the path from
that literal to the root. The product of their budgets is A. -/
inductive Tree.OneInput (j : ℕ) : Tree → ℕ → Prop
  | lit : OneInput j (.lit j) 1
  | left {a b : Tree} {A B : ℕ} (op : Op) :
      OneInput j a A → b.Fixed B → OneInput j (.bin op a b) (A * B)
  | right {a b : Tree} {A B : ℕ} (op : Op) :
      a.Fixed A → OneInput j b B → OneInput j (.bin op a b) (A * B)

private theorem undo_left {U V : ℤ} {u' w' : ℚ} (hv : FractionHeight 2 V v)
    (hw : FractionHeight 2 U w) (h : op.apply u v = some w)
    (h' : op.apply u' v = some w') (hne : w' ≠ w) :
    FractionHeight 2 (U*V) u := by
  apply hw.combine (by decide) hv
  cases op with
  | add =>
    obtain rfl := Option.some.inj h
    exact .inr (.inl (add_sub_cancel_right ..).symm)
  | sub =>
    obtain rfl := Option.some.inj h
    exact .inl (sub_add_cancel ..).symm
  | mul =>
    have hz : v ≠ 0 := by
      intro hz
      simp [Op.apply, hz] at h h'
      exact hne (h'.symm.trans h)
    obtain rfl := Option.some.inj h
    exact .inr (.inr (.inr ⟨hz, (mul_div_cancel_right₀ _ hz).symm⟩))
  | div =>
    by_cases hz : v = 0
    · simp [Op.apply, hz] at h
    · simp [Op.apply, hz] at h
      exact .inr (.inr (.inl ((div_eq_iff hz).mp h)))

private theorem undo_right {U V : ℤ} {v' w' : ℚ} (hu : FractionHeight 2 U u)
    (hw : FractionHeight 2 V w) (h : op.apply u v = some w)
    (h' : op.apply u v' = some w') (hne : w' ≠ w) :
    FractionHeight 2 (V*U) v := by
  cases op with
  | add =>
    obtain rfl := Option.some.inj h
    exact hw.combine (by decide) hu (.inr (.inl (add_sub_cancel_left ..).symm))
  | sub =>
    obtain rfl := Option.some.inj h
    rw [mul_comm]
    exact hu.combine (by decide) hw (.inr (.inl (sub_sub_cancel ..).symm))
  | mul =>
    apply undo_left (op := .mul) (u' := v') hu hw _ _ hne
    · simpa [Op.apply, mul_comm] using h
    · simpa [Op.apply, mul_comm] using h'
  | div =>
    have hv : v ≠ 0 := by intro hz; simp [Op.apply, hz] at h
    have hv' : v' ≠ 0 := by intro hz; simp [Op.apply, hz] at h'
    simp [Op.apply, hv, hv'] at h h'
    have hw0 : w ≠ 0 := by
      intro hw0
      have hu0 : u = 0 := by simpa [hw0] using (div_eq_iff hv).mp h
      exact hne (by rw [← h', hu0, zero_div, hw0])
    rw [mul_comm]
    apply hu.combine (by decide) hw
    exact .inr (.inr (.inr ⟨hw0, (eq_div_iff hw0).mpr
      (by rw [mul_comm]; exact ((div_eq_iff hv).mp h).symm)⟩))

/-- Solve back from the target along the unique path. A second, different
value rules out every attempted inversion of a zero multiplier. -/
theorem Tree.OneInput.bound (he : e.OneInput j A)
    (hx : e.value x = some v) (hy : e.value y = some w) (hne : w ≠ v)
    {U : ℤ} (hv : FractionHeight 2 U v) : ((x+j : ℕ) : ℤ) ≤ U * A := by
  induction he generalizing v w U with
  | lit =>
    simp only [value, Option.some.injEq] at hx
    rw [← hx, ← Nat.cast_add] at hv
    simpa using hv.nat_le
  | left op _ hb ih =>
    obtain ⟨p,q,hp,hq,hl⟩ := split_value hx
    obtain ⟨p',q',hp',hq',hr⟩ := split_value hy
    obtain ⟨rfl,hb'⟩ := hb hq hq'
    have hn : p' ≠ p := by rintro rfl; exact hne (Option.some.inj (hr.symm.trans hl))
    rw [Nat.cast_mul, ← mul_assoc, mul_right_comm U]
    exact ih hp hp' hn (undo_left hb' hv hl hr hne)
  | right op ha _ ih =>
    obtain ⟨p,q,hp,hq,hl⟩ := split_value hx
    obtain ⟨p',q',hp',hq',hr⟩ := split_value hy
    obtain ⟨rfl,ha'⟩ := ha hp hp'
    have hn : q' ≠ q := by rintro rfl; exact hne (Option.some.inj (hr.symm.trans hl))
    rw [Nat.cast_mul, ← mul_assoc]
    exact ih hq hq' hn (undo_right ha' hv hl hr hne)

/-- Every missing identity at width at least four is at least k. -/
theorem width_le_of_not_constant (hk : 4 ≤ k) (ht : ¬ Constant k t) : k ≤ t := by
  have h := quarter_square_lt_of_not_constant hk ht
  have hsq := Nat.mul_le_mul_right k hk
  omega

/-- After contracting constant blocks there is one varying input. Their
combined height fits the disjoint pairs, with that input left unused.
The matching may also certify blocks that are not syntactically differences. -/
def Tree.Matched (e : Tree) (k : ℕ) : Prop :=
  ∃ (j : Fin k) (r : ℕ) (D : DisjointDifferences k r) (A : ℕ),
    r ≤ (k-1)/2 ∧ (∀ i, j ≠ D.left i ∧ j ≠ D.right i) ∧
    e.OneInput j.val A ∧ A ≤ D.paddedProduct

theorem Tree.Matched.lt_lowerBound (hk : 4 ≤ k) (ht : ¬ Constant k t)
    (he : e.allowed k) (hm : e.Matched k) (hx : e.value x = some (t : ℚ)) :
    x < lowerBound k t := by
  obtain ⟨j,r,D,A,hr,hj,he',ha⟩ := hm
  obtain ⟨y,w,hy,hw⟩ := e.exists_other_value he hx ht
  have hkt := width_le_of_not_constant hk ht
  have hb : FractionHeight 2 t t := ⟨t, 1, one_ne_zero, by simp, by simp, by simp; omega⟩
  have hit : x + j.val ≤ t * A := by exact_mod_cast he'.bound hx hy hw hb
  let m := (k-1)/2
  have hm : 2*m < k := by unfold m; omega
  change x < t * (k-m)^m - m + 1
  by_cases hjm : j.val < m
  · have hs := Nat.mul_le_mul_left t (ha.trans_lt (D.paddedProduct_lt hk hm hr hj hjm))
    rw [Nat.mul_succ] at hs
    omega
  · have hs := Nat.mul_le_mul_left t (ha.trans (D.paddedProduct_le hk hm hr))
    omega

private theorem divide_matched (D : DisjointDifferences k r) (j : Fin k)
    (l : List (Fin r)) : (Tree.divideByDifferences D j l).OneInput j.val
      (l.map (fun i => max 2 (D.length i))).prod := by
  induction l with
  | nil => exact .lit
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_comm]
    apply Tree.OneInput.left .div ih
    simpa [DisjointDifferences.length, Nat.dist_eq_sub_of_le_right (D.lt i).le] using
      Tree.Fixed.difference (D.right i).val (D.left i).val

/-- Among matched trees the last possible start for any missing identity
is exactly the parallel-difference start, at every width. -/
theorem last_matched_hit (hk : 4 ≤ k) (ht : ¬ Constant k t) :
    IsGreatest {x : ℕ | ∃ e : Tree, e.allowed k ∧ e.Matched k ∧
      e.value x = some (t : ℚ)} (lowerBound k t - 1) := by
  constructor
  · let m := (k-1)/2
    have hm : 2*m < k := by unfold m; omega
    let D := DisjointDifferences.parallel hm.le
    let j : Fin k := ⟨m, by omega⟩
    have hj : ∀ i, j ≠ D.left i ∧ j ≠ D.right i := by
      intro i
      change (⟨m, _⟩ : Fin k) ≠ ⟨i.val, _⟩ ∧ (⟨m, _⟩ : Fin k) ≠ ⟨i.val + (k-m), _⟩
      simp only [ne_eq, Fin.mk.injEq]
      omega
    refine ⟨Tree.divideByDifferences D j (List.finRange m),
      Tree.divideByDifferences_allowed D j hj _ (List.nodup_finRange m),
      ⟨j, m, D, _, le_rfl, hj, divide_matched D j _, ?_⟩, ?_⟩
    · rw [← List.prod_toFinset _ (List.nodup_finRange m), List.toFinset_finRange]
      exact le_rfl
    · have hpos : D.product ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (D.length_pos i).ne'
      have hn : (D.product : ℚ) ≠ 0 := by exact_mod_cast hpos
      have ht' := width_le_of_not_constant hk ht
      have hl : m ≤ t * D.product :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      have heq : lowerBound k t - 1 + j.val = t * D.product := by
        change t * (k-m)^m - m + 1 - 1 + m = _
        rw [Nat.add_sub_cancel, ← DisjointDifferences.parallel_product hm.le]
        exact Nat.sub_add_cancel hl
      rw [Tree.divideByDifferences_value, ← List.prod_toFinset _ (List.nodup_finRange m),
        List.toFinset_finRange, ← Nat.cast_add, heq, Nat.cast_mul]
      exact congrArg some (mul_div_cancel_right₀ _ hn)
  · rintro x ⟨e,he,hm,hx⟩
    exact Nat.le_sub_one_of_lt (hm.lt_lowerBound hk ht he hx)

end RationalExpressions.Consecutive
