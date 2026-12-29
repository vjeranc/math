import Math.RationalExpressions.Consecutive.Magnitude
import Math.RationalExpressions.Consecutive.Regular
import Math.RationalExpressions.Consecutive.SmallTree
import Math.RationalExpressions.Consecutive.OneInput

/-! Division failures of smaller identities cannot move the proposed cutoff.
At every split one child uses at most half the window. Its zeros are stable.
Inverting each operation recovers enough child values to rebuild the answer. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive
open Polynomial
variable {k x t : ℕ} {a b e : Tree} {w : ℚ} {op : Op}

private theorem Tree.allowed_children (he : (bin op a b).allowed k) :
    a.allowed k ∧ b.allowed k ∧ a.labels.Disjoint b.labels ∧
    (a.labels.length ≤ k/2 ∨ b.labels.length ≤ k/2) := by
  have sub : (bin op a b).labels.toFinset ⊆ Finset.range k :=
    fun i hi => Finset.mem_range.mpr (he.2 i (List.mem_toFinset.mp hi))
  have hl := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup he.1, Finset.card_range, labels, List.length_append] at hl
  obtain ⟨ha,hb,hd⟩ := List.nodup_append'.mp he.1
  exact ⟨⟨ha,fun i hi => he.2 i (List.mem_append_left _ hi)⟩,
    ⟨hb,fun i hi => he.2 i (List.mem_append_right _ hi)⟩,hd,by omega⟩

private theorem Tree.stable (hk : 4 ≤ k) (hx : (k-(k-1)/2)^(k/2) < x + (k-1)/2)
    (he : e.allowed k) (hs : e.labels.length ≤ k/2) (hd : e.fraction.den ≠ 0) :
    e.fraction.StableAt x := by
  obtain ⟨v,hv,hz⟩ := small_value hk hx he hs hd
  exact Fraction.stableAt_of_value (by rw [fraction_spec]; exact hv) hz

/-- Rebuild the magnitude of any nonzero regular output. For zero we can omit
the input in an enclosing sum. The identity case is treated separately. -/
theorem Tree.magnitude_of_regular (hk : 4 ≤ k) (hx : (k-(k-1)/2)^(k/2) < x + (k-1)/2)
    (he : e.allowed k) (hr : e.fraction.Regular x w) : Magnitude e.labels x w := by
  induction e generalizing w with
  | lit i =>
    have hw := hr.eval_eq
    simp [fraction] at hw
    subst w
    exact .inr ⟨lit i,he.1,fun _ hi => hi,by simp [value,abs_of_nonneg (by positivity : 0 ≤ (x : ℚ) + i)]⟩
  | bin op a b ih jh =>
    by_cases hw : w = 0
    · exact .inl hw
    obtain ⟨ha,hb,hd,hs⟩ := allowed_children he
    rw [fraction] at hr
    obtain ⟨da,db⟩ := Fraction.den_children hr.1
    have hh := hs.imp (fun h => stable hk hx ha h da) (fun h => stable hk hx hb h db)
    obtain ⟨u,v,hu,hv,hop⟩ := hr.split (.inl hw) hh
    exact (ih ha hu).combine (jh hb hv) hd hop

theorem Tree.identity.regular (hi : e.identity t) (x : ℕ) :
    e.fraction.Regular x (t : ℚ) :=
  ⟨hi.1,C (t : ℚ),1,by simp,by simp,by rw [hi.2,mul_one]⟩

private theorem Tree.zero_using (hk : 4 ≤ k) (hx : (k-(k-1)/2)^(k/2) < x + (k-1)/2)
    (he : e.allowed k) (hd : e.fraction.den ≠ 0) (hn : e.fraction.num = 0) :
    Using e.labels x 0 := by
  induction e with
  | lit i =>
    have h := congrArg (fun p : ℚ[X] => p.coeff 1) hn
    simp [fraction] at h
  | bin op a b ih jh =>
    obtain ⟨ha,hb,hdis,hs⟩ := allowed_children he
    rw [fraction] at hd hn
    obtain ⟨da,db⟩ := Fraction.den_children hd
    by_cases za : a.fraction.num = 0
    · exact (ih ha da za).mono (List.subset_append_left _ _)
    by_cases zb : b.fraction.num = 0
    · exact (jh hb db zb).mono (List.subset_append_right _ _)
    have hadd : op = .add ∨ op = .sub := by
      cases op <;> simp [Fraction.combine,za,zb,db] at hn ⊢
    have hh := hs.imp (fun h => stable hk hx ha h da) (fun h => stable hk hx hb h db)
    have hr : (a.fraction.combine b.fraction op).Regular x 0 :=
      ⟨hd,0,1,by simp,by simp,by simp [hn]⟩
    obtain ⟨u,v,hu,hv,hop⟩ := hr.split (.inr hadd) hh
    have heq : |u| = |v| := by
      rcases hadd with rfl | rfl
      · have : u = -v := eq_neg_of_add_eq_zero_left (Option.some.inj hop)
        simp [this]
      · rw [sub_eq_zero.mp (Option.some.inj hop)]
    have both : u ≠ 0 ∧ v ≠ 0 := by
      have lone : u ≠ 0 ∨ v ≠ 0 := hh.imp
        (fun h hz => za (h.2 (by rw [hu.eval_eq,hz,zero_mul])))
        (fun h hz => zb (h.2 (by rw [hv.eval_eq,hz,zero_mul])))
      have hz : u = 0 ↔ v = 0 := by rw [← abs_eq_zero,heq,abs_eq_zero]
      tauto
    exact ((magnitude_of_regular hk hx ha hu).resolve_left both.1).combine
      ((magnitude_of_regular hk hx hb hv).resolve_left both.2) hdis
        (op := .sub) (by simp [Op.apply,heq])

/-- An identity can be realized using a subset of its original labels at
every input past the small-subtree bound, including holes of the identity. -/
theorem Tree.identity.using_subset (hk : 4 ≤ k)
    (hx : (k-(k-1)/2)^(k/2) < x + (k-1)/2) (he : e.allowed k) (hi : e.identity t) :
    Using e.labels x (t : ℚ) := by
  by_cases ht : t = 0
  · subst t
    simpa using zero_using hk hx he hi.1 (by simpa using hi.2)
  have h := (magnitude_of_regular hk hx he (hi.regular x)).resolve_left (by exact_mod_cast ht)
  simpa using h

theorem hits_of_constant (hk : 4 ≤ k)
    (hx : (k-(k-1)/2)^(k/2) < x + (k-1)/2) (hc : Constant k t) : Hits k x t := by
  obtain ⟨e,he,hi⟩ := hc
  obtain ⟨e',hn,hs,hv⟩ := hi.using_subset hk hx he
  exact ⟨e',⟨hn,fun i h => he.2 i (hs h)⟩,hv⟩

theorem hits_below_firstMissing (hk : 4 ≤ k)
    (hx : lowerBound k (firstMissing k) ≤ x) (ht : t < firstMissing k) : Hits k x t := by
  have hc : Constant k t := by
    by_contra h
    exact ht.not_ge ((firstMissing_isLeast k).2 h)
  apply hits_of_constant hk _ hc
  have ht' := width_le_of_not_constant hk (firstMissing_isLeast k).1
  let m := (k-1)/2
  let d := k-m
  change firstMissing k * d^m - m + 1 ≤ x at hx
  change d^(k/2) < x+m
  calc
    d^(k/2) ≤ d^(m+1) := Nat.pow_le_pow_right (by unfold d m; omega) (by unfold m; omega)
    _ = d*d^m := by rw [pow_succ,mul_comm]
    _ ≤ firstMissing k * d^m := Nat.mul_le_mul_right _ (by unfold d; omega)
    _ < x+m := by omega

/-- Only one target needs to be excluded. Smaller formal identities cannot
postpone the cutoff, even if a particular expression is undefined. -/
theorem cutoff_eq_iff_no_late_hit (hk : 4 ≤ k) :
    cutoff k = lowerBound k (firstMissing k) ↔
      ∀ x ≥ lowerBound k (firstMissing k), ¬ Hits k x (firstMissing k) := by
  constructor
  · intro h x hx
    exact ((cutoff_isLeast k).1 x (h.symm ▸ hx)).1
  · intro h
    refine le_antisymm ((cutoff_isLeast k).2 ?_) (bound_le_cutoff hk)
    intro x hx
    exact ⟨h x hx,fun y hy => le_of_not_gt fun hlt => hy (hits_below_firstMissing hk hx hlt)⟩

end RationalExpressions.Consecutive
