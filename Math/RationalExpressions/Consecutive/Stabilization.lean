import Math.RationalExpressions.Consecutive.Grammar

/-!
For a fixed finite window each target either occurs identically or disappears
eventually. Clearing denominators must preserve every intermediate division.
-/
set_option autoImplicit false
namespace RationalExpressions.Consecutive
open Polynomial Filter

private theorem Tree.labels_pos (e : Tree) : 0 < e.labels.length := by
  induction e with
  | lit i => simp [labels]
  | bin op a b ih _ => simp only [labels, List.length_append]; omega

private theorem finite_bounded (k n : ℕ) :
    {e : Tree | e.allowed k ∧ e.labels.length ≤ n}.Finite := by
  induction n with
  | zero =>
    apply Set.finite_empty.subset
    intro e he
    have := e.labels_pos
    exact (Nat.not_le.mpr this he.2).elim
  | succ n ih =>
    apply (((Set.finite_Iio k).image Tree.lit).union
      (Set.finite_iUnion (fun op : Op => ih.image2 (Tree.bin op) ih))).subset
    rintro (i | ⟨op,a,b⟩) ⟨⟨hn, hb⟩, hl⟩
    · exact Or.inl ⟨i, hb i (by simp [Tree.labels]), rfl⟩
    · simp only [Tree.labels, List.length_append] at hl
      have := a.labels_pos
      have := b.labels_pos
      refine Or.inr (Set.mem_iUnion.mpr ⟨op, a, ⟨⟨List.Nodup.of_append_left hn, ?_⟩, ?_⟩,
        b, ⟨⟨List.Nodup.of_append_right hn, ?_⟩, ?_⟩, rfl⟩)
      · exact fun i hi => hb i (List.mem_append_left _ hi)
      · omega
      · exact fun i hi => hb i (List.mem_append_right _ hi)
      · omega

/-- Each tree consumes a nonempty subset of labels, with no repetitions. -/
theorem finite_allowed (k : ℕ) : {e : Tree | e.allowed k}.Finite := by
  apply (finite_bounded k k).subset
  intro e he
  refine ⟨he, ?_⟩
  have sub : e.labels.toFinset ⊆ Finset.range k :=
    fun i hi => Finset.mem_range.mpr (he.2 i (List.mem_toFinset.mp hi))
  simpa only [List.toFinset_card_of_nodup he.1, Finset.card_range] using
    Finset.card_le_card sub

/-- The denominator records all illegal specializations, including any
zeros that would disappear when reducing the final rational function. -/
structure Fraction where
  num : ℚ[X]
  den : ℚ[X]

noncomputable section

def Fraction.atInput (f : Fraction) (x : ℕ) : Option ℚ :=
  if f.den.eval (x : ℚ) = 0 then none
  else some (f.num.eval (x : ℚ) / f.den.eval (x : ℚ))

/-- The extra factor b.den in both components of the quotient keeps the
right subtree's poles even if its denominator moves to the numerator. -/
def Fraction.combine (a b : Fraction) : Op → Fraction
  | .add => ⟨a.num*b.den + b.num*a.den, a.den*b.den⟩
  | .sub => ⟨a.num*b.den - b.num*a.den, a.den*b.den⟩
  | .mul => ⟨a.num*b.num, a.den*b.den⟩
  | .div => ⟨a.num*b.den*b.den, a.den*b.num*b.den⟩

theorem Fraction.combine_atInput (a b : Fraction) (op : Op) (x : ℕ) :
    (a.combine b op).atInput x = (do
      let u ← a.atInput x
      let v ← b.atInput x
      op.apply u v) := by
  by_cases ha : a.den.eval (x : ℚ) = 0
  · cases op <;> simp [combine, atInput, ha]
  by_cases hb : b.den.eval (x : ℚ) = 0
  · cases op <;> simp [combine, atInput, hb]
  cases op with
  | add => simp [combine, atInput, ha, hb, Op.apply, div_add_div _ _ ha hb, mul_comm]
  | sub => simp [combine, atInput, ha, hb, Op.apply, div_sub_div _ _ ha hb, mul_comm]
  | mul => simp [combine, atInput, ha, hb, Op.apply, div_mul_div_comm]
  | div =>
    by_cases hz : b.num.eval (x : ℚ) = 0
    · simp [combine, atInput, ha, hb, hz, Op.apply]
    simp [combine, atInput, ha, hb, hz, Op.apply]
    field_simp

def Tree.fraction : Tree → Fraction
  | .lit i => ⟨X + C (i : ℚ), 1⟩
  | .bin op a b => a.fraction.combine b.fraction op

theorem Tree.fraction_spec (e : Tree) (x : ℕ) :
    e.fraction.atInput x = e.value x := by
  induction e with
  | lit i => simp [fraction, Fraction.atInput, value]
  | bin op a b ih jh => rw [fraction, Fraction.combine_atInput, ih, jh, value]

/-- A formal identity with a nonempty domain. -/
def Tree.identity (e : Tree) (t : ℕ) : Prop :=
  e.fraction.den ≠ 0 ∧ e.fraction.num = C (t : ℚ) * e.fraction.den

def Constant (k t : ℕ) : Prop :=
  ∃ e : Tree, e.allowed k ∧ e.identity t

private theorem eventually_eval_zero (p : ℚ[X]) :
    ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) = 0 ↔ p = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  have finite : {n : ℕ | p.IsRoot (n : ℚ)}.Finite :=
    (finite_setOfPred_isRoot hp).preimage (Nat.cast_injective.injOn)
  filter_upwards [finite.eventually_cofinite_notMem.filter_mono atTop_le_cofinite] with n hn
  exact iff_of_false hn hp

/-- Each tree agrees with its identity test at every sufficiently large input. -/
theorem Tree.eventually_value (e : Tree) (t : ℕ) :
    ∀ᶠ x in atTop, e.value x = some (t : ℚ) ↔ e.identity t := by
  filter_upwards [eventually_eval_zero e.fraction.den,
    eventually_eval_zero (e.fraction.num - C (t : ℚ) * e.fraction.den)] with x hd hn
  rw [← fraction_spec, Fraction.atInput, identity]
  by_cases hz : e.fraction.den.eval (x : ℚ) = 0
  · simp [hd.mp hz]
  rw [ite_eq_right hz, Option.some.injEq, div_eq_iff hz, and_iff_right (mt hd.mpr hz)]
  simpa only [eval_sub, eval_mul, eval_C, sub_eq_zero] using hn

/-- A hit of a missing identity is genuinely variable, even when some
intermediate divisions fail at other starts. -/
theorem Tree.exists_other_value {k t x : ℕ} {e : Tree} (he : e.allowed k)
    (hx : e.value x = some (t : ℚ)) (ht : ¬ Constant k t) :
    ∃ y v, e.value y = some v ∧ v ≠ (t : ℚ) := by
  have hd : e.fraction.den ≠ 0 := by
    intro h
    simp [← fraction_spec, Fraction.atInput, h] at hx
  obtain ⟨y, hy, hv⟩ :=
    ((eventually_eval_zero e.fraction.den).and (e.eventually_value t)).exists
  have hs : e.value y = some (e.fraction.num.eval (y : ℚ) / e.fraction.den.eval (y : ℚ)) := by
    simp [← fraction_spec, Fraction.atInput, mt hy.mp hd]
  exact ⟨y, _, hs, fun h => ht ⟨e, he, hv.mp (h ▸ hs)⟩⟩

/-- For any fixed width and target, representability eventually agrees
with the existence of an identity among the labelled trees. -/
theorem eventually_hits (k t : ℕ) :
    ∀ᶠ x in atTop, Hits k x t ↔ Constant k t := by
  have hall : ∀ᶠ x in atTop, ∀ e : Tree, e.allowed k →
      (e.value x = some (t : ℚ) ↔ e.identity t) :=
    (finite_allowed k).eventually_all.mpr fun e _ => e.eventually_value t
  filter_upwards [hall] with x hx
  exact ⟨fun ⟨e, he, hv⟩ => ⟨e, he, (hx e he).mp hv⟩,
    fun ⟨e, he, hi⟩ => ⟨e, he, (hx e he).mpr hi⟩⟩

theorem finite_constants (k : ℕ) : {t : ℕ | Constant k t}.Finite := by
  have hs (e : Tree) : {t : ℕ | e.identity t}.Subsingleton := by
    intro t ht u hu
    exact Nat.cast_injective (R := ℚ) (C_injective
      (mul_right_cancel₀ ht.1 (ht.2.symm.trans hu.2)))
  apply ((finite_allowed k).biUnion (fun e _ => (hs e).finite)).subset
  rintro t ⟨e,he,ht⟩
  exact Set.mem_iUnion₂.mpr ⟨e, he, ht⟩

open scoped Classical

/-- First missing nonnegative identity. For widths at least four, zero
itself is attained, so this is also the first missing positive identity. -/
def firstMissing (k : ℕ) : ℕ := Nat.find (finite_constants k).exists_notMem

theorem firstMissing_isLeast (k : ℕ) :
    IsLeast {t : ℕ | ¬ Constant k t} (firstMissing k) :=
  ⟨Nat.find_spec (finite_constants k).exists_notMem,
    fun _ h => Nat.find_min' (finite_constants k).exists_notMem h⟩

theorem eventually_gap (k : ℕ) : ∀ᶠ x in atTop, Gap k x (firstMissing k) := by
  have hg := firstMissing_isLeast k
  have hall : ∀ᶠ x in atTop, ∀ t ∈ Set.Iic (firstMissing k), Hits k x t ↔ Constant k t :=
    (Set.finite_Iic _).eventually_all.mpr fun t _ => eventually_hits k t
  filter_upwards [hall] with x hx
  refine ⟨fun h => hg.1 ((hx _ (Set.mem_Iic.mpr le_rfl)).mp h), ?_⟩
  intro t ht
  by_contra! h
  exact (not_le_of_gt h) (hg.2 (fun hc => ht ((hx t h.le).mpr hc)))

theorem hits_zero {k : ℕ} (hk : 4 ≤ k) (x : ℕ) : Hits k x 0 := by
  refine ⟨.bin .sub (.bin .sub (.lit 1) (.lit 0)) (.bin .sub (.lit 3) (.lit 2)), ?_, ?_⟩
  · simp [Tree.allowed, Tree.labels]; omega
  · simp [Tree.value, Op.apply]
    ring

theorem firstMissing_pos {k : ℕ} (hk : 4 ≤ k) : 0 < firstMissing k := by
  obtain ⟨x, hx⟩ := (eventually_gap k).exists
  by_contra! h
  exact hx.1 ((Nat.eq_zero_of_le_zero h).symm ▸ hits_zero hk x)

end
end RationalExpressions.Consecutive
