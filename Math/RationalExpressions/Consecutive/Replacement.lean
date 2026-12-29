import Math.RationalExpressions.Consecutive.Grammar

/-! Local transformations preserve evaluation, including undefined values.
Using a subset of the original labels makes each transformation valid inside
a larger tree and at every translation of its offsets. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive.Tree

/-- A replacement preserves the partial function and introduces no new labels
or repetitions when used in a legal tree. -/
structure Replaces (new old : Tree) : Prop where
  subset : new.labels ⊆ old.labels
  nodup : old.labels.Nodup → new.labels.Nodup
  same : ∀ x, new.value x = old.value x

variable {a b c d : Tree} {k : ℕ}

theorem Replaces.allowed (h : a.Replaces b) (hb : b.allowed k) : a.allowed k :=
  ⟨h.nodup hb.1, fun i hi => hb.2 i (h.subset hi)⟩

theorem Replaces.refl (a : Tree) : a.Replaces a :=
  ⟨fun _ h => h, id, fun _ => rfl⟩

theorem Replaces.trans (h : a.Replaces b) (g : b.Replaces c) : a.Replaces c :=
  ⟨fun _ hi => g.subset (h.subset hi), h.nodup ∘ g.nodup, fun x => (h.same x).trans (g.same x)⟩

theorem Replaces.bin (op : Op) (h : a.Replaces b) (g : c.Replaces d) :
    (bin op a c).Replaces (bin op b d) := by
  constructor
  · intro i hi
    simp only [labels, List.mem_append] at hi ⊢
    exact hi.imp (fun hi => h.subset hi) (fun hi => g.subset hi)
  · simp only [labels, List.nodup_append']
    rintro ⟨hb, hd, disj⟩
    exact ⟨h.nodup hb, g.nodup hd, fun _ hi hj => disj (h.subset hi) (g.subset hj)⟩
  · intro x
    simp only [value, h.same x, g.same x]

def shift (s : ℕ) : Tree → Tree
  | lit i => lit (s + i)
  | bin op u v => bin op (shift s u) (shift s v)

theorem labels_shift (s : ℕ) (u : Tree) :
    (u.shift s).labels = u.labels.map (s + ·) := by
  induction u <;> simp [shift, labels, *]

theorem value_shift (s x : ℕ) (u : Tree) : (u.shift s).value x = u.value (x+s) := by
  induction u <;> simp [shift, value, add_assoc, *]

theorem Replaces.shift (s : ℕ) (h : a.Replaces b) :
    (a.shift s).Replaces (b.shift s) := by
  constructor
  · rw [labels_shift, labels_shift]
    exact List.map_subset _ h.subset
  · simp only [labels_shift, List.nodup_map_iff (add_right_injective s)]
    exact h.nodup
  · intro x
    rw [value_shift, value_shift, h.same]

end RationalExpressions.Consecutive.Tree
