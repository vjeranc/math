import Math.RationalExpressions.Consecutive.Stabilization
import Math.RationalExpressions.Consecutive.LastWitness

/-! The first permanent gap and a lower bound for where it begins. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive

/-- At every start from C onward the first gap equals the first missing identity. -/
def Permanent (k C : ℕ) : Prop := ∀ x ≥ C, Gap k x (firstMissing k)

theorem exists_permanent (k : ℕ) : ∃ C, Permanent k C :=
  Filter.eventually_atTop.mp (eventually_gap k)

open scoped Classical in
noncomputable def cutoff (k : ℕ) : ℕ := Nat.find (exists_permanent k)

open scoped Classical in
theorem cutoff_isLeast (k : ℕ) : IsLeast {C | Permanent k C} (cutoff k) :=
  ⟨Nat.find_spec (exists_permanent k), fun _ h => Nat.find_min' (exists_permanent k) h⟩

/-- One past the starting value at which parallel differences make t. -/
def lowerBound (k t : ℕ) : ℕ :=
  let m := (k-1)/2
  t * (k-m)^m - m + 1

theorem bound_le_cutoff {k : ℕ} (hk : 4 ≤ k) :
    lowerBound k (firstMissing k) ≤ cutoff k :=
  lastWitness_lt_cutoff (m := (k-1)/2) (by omega) (cutoff_isLeast k).1

/-- Statements proved from the constructions alone. The field 'sharp_iff'
isolates precisely the extra exclusion required for equality. -/
structure GapBounds (k t C : ℕ) : Prop where
  covers : ∀ x y : ℕ, y < t → Hits k x y
  previous : Hits k (C-1) t
  gap_iff : ∀ x, Gap k x t ↔ ¬ Hits k x t
  gap_lower : t ≤ firstMissing k
  cutoff_lower : C ≤ cutoff k
  sharp_iff : (firstMissing k = t ∧ cutoff k = C) ↔ ∀ x ≥ C, ¬ Hits k x t

/-- Given uniform coverage below t, all later starts have gap t precisely
when all later starts fail to make t itself. -/
theorem bounds_of_coverage {k t : ℕ} (hk : 4 ≤ k)
    (ht : (k-1)/2 ≤ t) (h : ∀ x y : ℕ, y < t → Hits k x y) :
    GapBounds k t (lowerBound k t) := by
  have hc : Permanent k (cutoff k) := (cutoff_isLeast k).1
  have hgap (x) : Gap k x t ↔ ¬ Hits k x t :=
    ⟨fun g => g.1, fun hn => ⟨hn, fun y hy => le_of_not_gt fun hlt => hy (h x y hlt)⟩⟩
  have hle : t ≤ firstMissing k := by
    by_contra! hlt
    exact (hc _ le_rfl).1 (h _ _ hlt)
  have hlo : lowerBound k t ≤ cutoff k := by
    apply le_trans _ (bound_le_cutoff hk)
    exact Nat.succ_le_succ (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hle) _)
  refine ⟨h, ?_, hgap, hle, hlo, ?_⟩
  · have hd : 0 < k - (k-1)/2 := by omega
    exact lastWitness (m := (k-1)/2) (by omega)
      (ht.trans (Nat.le_mul_of_pos_right _ (pow_pos hd _)))
  constructor
  · rintro ⟨rfl, e⟩ x hx
    exact (hc x (e.symm ▸ hx)).1
  · intro hn
    have hg (x) (hx : lowerBound k t ≤ x) := (hgap x).mpr (hn x hx)
    have he := (hc _ le_rfl).unique (hg _ hlo)
    exact ⟨he, le_antisymm ((cutoff_isLeast k).2 fun x hx => he.symm ▸ hg x hx) hlo⟩

end RationalExpressions.Consecutive
