import Math.RationalExpressions.Consecutive.Grammar

/-! Recovering magnitudes on subsets of a tree's original labels. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive.Tree

/-- An expression on a subset of the available labels, with no repetitions. -/
def Using (s : List ℕ) (x : ℕ) (v : ℚ) : Prop :=
  ∃ e : Tree, e.labels.Nodup ∧ e.labels ⊆ s ∧ e.value x = some v

/-- A zero branch may be dropped without using any label. -/
def Magnitude (s : List ℕ) (x : ℕ) (v : ℚ) : Prop :=
  v = 0 ∨ Using s x |v|

variable {s t : List ℕ} {x : ℕ} {u v w : ℚ} {op : Op}

theorem Using.mono (h : Using s x u) (hs : s ⊆ t) : Using t x u := by
  obtain ⟨e, hn, hsub, he⟩ := h
  exact ⟨e, hn, fun {_} hi => hs (hsub hi), he⟩

theorem Using.combine (hu : Using s x u) (hv : Using t x v) (hd : s.Disjoint t)
    (hop : op.apply u v = some w) : Using (s++t) x w := by
  obtain ⟨a, ha, hs, ea⟩ := hu
  obtain ⟨b, hb, ht, eb⟩ := hv
  refine ⟨.bin op a b, List.nodup_append.mpr ⟨ha, hb, ?_⟩, ?_, ?_⟩
  · rintro i hi j hj rfl
    exact List.disjoint_left.mp hd (hs hi) (ht hj)
  · intro i hi
    exact List.mem_append.mpr ((List.mem_append.mp hi).imp (fun h => hs h) (fun h => ht h))
  · simpa [value, ea, eb] using hop

private theorem abs_options (u v : ℚ) :
    |u+v| = |u|+|v| ∨ |u+v| = |u|-|v| ∨ |u+v| = |v|-|u| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> grind

private theorem Magnitude.add (hu : Magnitude s x u) (hv : Magnitude t x v)
    (hd : s.Disjoint t) : Magnitude (s++t) x (u+v) := by
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact Or.inl (zero_add _)
  · right
    rw [zero_add]
    exact hv.mono (List.subset_append_right _ _)
  · right
    rw [add_zero]
    exact hu.mono (List.subset_append_left _ _)
  right
  rcases abs_options u v with h | h | h <;> rw [h]
  · exact hu.combine hv hd (op := .add) rfl
  · exact hu.combine hv hd (op := .sub) rfl
  · refine (hv.combine hu hd.symm (op := .sub) rfl).mono ?_
    intro i hi
    exact List.mem_append.mpr (List.mem_append.mp hi).symm

/-- Sums and differences may require reversing the order of subtraction.
Products and quotients use the magnitudes in their original order. -/
theorem Magnitude.combine (hu : Magnitude s x u) (hv : Magnitude t x v)
    (hd : s.Disjoint t) (hop : op.apply u v = some w) : Magnitude (s++t) x w := by
  cases op with
  | add =>
    rw [← Option.some.inj hop]
    exact hu.add hv hd
  | sub =>
    rw [← Option.some.inj hop, sub_eq_add_neg]
    exact hu.add (by simpa [Magnitude] using hv) hd
  | mul =>
    rw [← Option.some.inj hop]
    rcases hu with rfl | hu
    · exact Or.inl (zero_mul _)
    rcases hv with rfl | hv
    · exact Or.inl (mul_zero _)
    right
    rw [abs_mul]
    exact hu.combine hv hd (op := .mul) rfl
  | div =>
    by_cases hz : v = 0
    · simp [Op.apply, hz] at hop
    rw [Op.apply, ite_eq_right hz, Option.some.injEq] at hop
    rw [← hop]
    rcases hu with rfl | hu
    · exact Or.inl (zero_div _)
    right
    rw [abs_div]
    exact hu.combine (hv.resolve_left hz) hd (op := .div)
      (by simp [Op.apply, abs_ne_zero.mpr hz])

end RationalExpressions.Consecutive.Tree
