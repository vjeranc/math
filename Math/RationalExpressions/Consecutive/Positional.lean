import Math.RationalExpressions.Consecutive.DifferenceExpression
import Math.RationalExpressions.Consecutive.Stabilization

/-! A uniform interval of identities from positional notation. Any prescribed
list of short positive differences can be realized without repeating a label.
Digits 1 through b avoid spending a difference to express a zero digit. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive

variable {b n k t : ℕ}

namespace DifferenceExpression

/-- A pair stores a left endpoint and a positive length. The expression
subtracts the left input from the right one, so the right label comes first. -/
def pairLabels (p : ℕ × ℕ) : List ℕ := [p.1 + p.2, p.1]

private theorem labels_length (ps : List (ℕ × ℕ)) :
    (ps.flatMap pairLabels).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [pairLabels, ih, Nat.mul_add]

private theorem first_free (used : List ℕ) :
    ∃ a ≤ used.length, a ∉ used ∧ ∀ i < a, i ∈ used := by
  have h : used.toFinset.card < (Finset.range (used.length+1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le used.toFinset_card_le
  obtain ⟨i, hi, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  have hi' := Finset.mem_range.mp hi
  have hfree' : i ∉ used := mt List.mem_toFinset.mpr hfree
  have ex : ∃ a, a ∉ used := ⟨i, hfree'⟩
  exact ⟨Nat.find ex, (Nat.find_min' ex hfree').trans (by omega), Nat.find_spec ex,
    fun _ hj => not_not.mp (Nat.find_min ex hj)⟩

/-- Process the lengths from smallest to largest. Taking the first free left
endpoint makes the right endpoints strictly increasing as well. -/
private theorem pack_sorted (ds : List ℕ) (hs : ds.Pairwise (· ≥ ·))
    (hd : ∀ d ∈ ds, 0 < d ∧ d ≤ b) :
    ∃ ps : List (ℕ × ℕ), ps.map Prod.snd = ds ∧ (ps.flatMap pairLabels).Nodup ∧
      (∀ i ∈ ps.flatMap pairLabels, i+2 ≤ 2*ds.length + b) ∧
      ∀ p ∈ ps, ∀ i ≤ p.1, i ∈ ps.flatMap pairLabels := by
  induction ds with
  | nil => exact ⟨[], by simp⟩
  | cons d ds ih =>
    obtain ⟨hmax, hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨hd0, hdb⟩ := hd d (by simp)
    obtain ⟨ps, hps, hn, hb, hp⟩ := ih hs' fun i hi => hd i (by simp [hi])
    obtain ⟨a, ha, hfree, hlt⟩ := first_free (ps.flatMap pairLabels)
    have hlen : ps.length = ds.length := by simpa using congrArg List.length hps
    rw [labels_length, hlen] at ha
    have right : a+d ∉ ps.flatMap pairLabels := by
      intro hx
      obtain ⟨p, hmem, he⟩ := List.mem_flatMap.mp hx
      have hleft : p.1 < a := lt_of_not_ge fun h => hfree (hp p hmem a h)
      have hd' : p.2 ≤ d := hmax p.2 (hps ▸ List.mem_map_of_mem hmem)
      simp [pairLabels] at he
      omega
    refine ⟨(a,d) :: ps, by simp [hps], ?_, ?_, ?_⟩
    · simp [pairLabels, hfree, right, hn, hd0.ne']
    · intro i hi
      simp [pairLabels] at hi
      rw [List.length_cons]
      rcases hi with rfl | rfl | hi
      · omega
      · omega
      · have := hb i (by simpa [pairLabels] using hi)
        omega
    · intro p hmem i hi
      rcases List.mem_cons.mp hmem with rfl | hold
      · change i ≤ a at hi
        rcases hi.eq_or_lt with rfl | h
        · simp [pairLabels]
        · simp [pairLabels, hlt i h]
      · simp [pairLabels, hp p hold i hi]

/-- Every list of r positive lengths at most b fits, in its prescribed order,
among `2*r+b-1` consecutive inputs, with all endpoints distinct. -/
theorem pack (ds : List ℕ) (hd : ∀ d ∈ ds, 0 < d ∧ d ≤ b) :
    ∃ ps : List (ℕ × ℕ), ps.map Prod.snd = ds ∧ (ps.flatMap pairLabels).Nodup ∧
      ∀ i ∈ ps.flatMap pairLabels, i+2 ≤ 2*ds.length + b := by
  let ge (a b : ℕ) := decide (a ≥ b)
  have sorted : (ds.mergeSort ge).Pairwise (· ≥ ·) := by
    have hs := List.pairwise_mergeSort (le := ge)
      (by simp [ge]; intros; omega) (by simp [ge]; intros; omega) ds
    simpa only [ge, decide_eq_true_eq] using hs
  have perm := List.mergeSort_perm ds ge
  obtain ⟨ps, hps, hn, hb, _⟩ := pack_sorted _ sorted fun d h => hd d (perm.mem_iff.mp h)
  have restore : Relation.Comp (fun l q => l = List.map Prod.snd q) List.Perm ds ps := by
    rw [List.eq_map_comp_perm]
    simpa only [hps] using perm.symm
  obtain ⟨qs, hqs, hperm⟩ := restore
  have labels := hperm.flatMap_right pairLabels
  rw [perm.length_eq] at hb
  exact ⟨qs, hqs.symm, labels.symm.nodup hn, fun i h => hb i (labels.mem_iff.mp h)⟩

end DifferenceExpression

/-- Largest number written in n digits with the bijective base-b digits 1 to b. -/
def positionalLimit (b n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, b^(i+1)

theorem positionalLimit_succ (b n : ℕ) :
    positionalLimit b (n+1) = b * positionalLimit b n + b := by
  unfold positionalLimit
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ' b (_+1), zero_add, pow_one]

namespace DifferenceExpression

/-- The order of lengths is the leaf order of Horner's expression.
Any placement realizing them works, so disjointness can be handled separately. -/
private theorem horner (hb : 2 ≤ b) (ht : 0 < t) (h : t ≤ positionalLimit b n) :
    ∃ ds : List ℕ, ds.length + 1 ≤ 2*n ∧ (∀ d ∈ ds, 0 < d ∧ d ≤ b) ∧
      ∀ ps : List (ℕ × ℕ), ps.map Prod.snd = ds →
        ∃ w : DifferenceExpression, w.result = t ∧ w.tree.labels = ps.flatMap pairLabels := by
  induction n generalizing t with
  | zero => simp [positionalLimit] at h; omega
  | succ n ih =>
    by_cases small : t ≤ b
    · refine ⟨[t], by simp, by simp [ht, small], ?_⟩
      intro ps hps
      obtain ⟨⟨a,d⟩, qs, rfl, hd, hq⟩ := List.map_eq_cons_iff.mp hps
      simp only [List.map_eq_nil_iff] at hq
      subst qs
      change d = t at hd
      subst d
      exact ⟨.d (a+t) a, by simp [result], by simp [tree, Tree.labels, pairLabels]⟩
    let q := (t-1) / b
    let d := (t-1) % b + 1
    have hb' : 0 < b := by omega
    have hd : 0 < d ∧ d ≤ b := by
      have := Nat.mod_lt (t-1) hb'
      unfold d
      omega
    have decomp : t = d + b*q := by
      have := Nat.mod_add_div (t-1) b
      unfold d q
      omega
    have hq : q ≤ positionalLimit b n := by
      rw [positionalLimit_succ] at h
      by_contra! hlt
      have := Nat.mul_le_mul_left b hlt
      rw [Nat.mul_succ] at this
      omega
    obtain ⟨ds, hl, hs, hw⟩ := ih (t := q) (Nat.div_pos (by omega) hb') hq
    refine ⟨d :: b :: ds, by simp; omega, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hd
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨hb', le_rfl⟩
      · exact hs a ha
    intro ps hps
    obtain ⟨⟨i,u⟩, qs, rfl, hu, hqs⟩ := List.map_eq_cons_iff.mp hps
    obtain ⟨⟨j,v⟩, rs, rfl, hv, hrs⟩ := List.map_eq_cons_iff.mp hqs
    change u = d at hu
    change v = b at hv
    subst u v
    obtain ⟨w, he, he'⟩ := hw rs hrs
    refine ⟨.add (.d (i+d) i) (.mul (.d (j+b) j) w), ?_, ?_⟩
    · simp [result, he, decomp]
    · simp [tree, Tree.labels, he', pairLabels]

/-- Every positive target through the positional limit has a single legal
expression using only disjoint differences, multiplication and addition. -/
theorem positional (hb : 2 ≤ b) (hfit : 4*n + b ≤ k+3)
    (ht : 0 < t) (h : t ≤ positionalLimit b n) :
    ∃ w : DifferenceExpression, w.result = t ∧ w.tree.allowed k := by
  obtain ⟨ds, hl, hs, hw⟩ := horner hb ht h
  obtain ⟨ps, hps, hn, hbnd⟩ := pack ds hs
  obtain ⟨w, he, he'⟩ := hw ps hps
  refine ⟨w, he, ?_⟩
  rw [Tree.allowed, he']
  exact ⟨hn, fun i hi => by have := hbnd i hi; omega⟩

end DifferenceExpression

theorem hits_of_le_positionalLimit (hk : 4 ≤ k) (hb : 2 ≤ b) (hfit : 4*n + b ≤ k+3)
    (ht : t ≤ positionalLimit b n) (x : ℕ) : Hits k x t := by
  rcases Nat.eq_zero_or_pos t with rfl | pos
  · exact hits_zero hk x
  obtain ⟨w, hw, ha⟩ := DifferenceExpression.positional hb hfit pos ht
  exact ⟨w.tree, ha, by simp [DifferenceExpression.value, hw]⟩

theorem constant_of_le_positionalLimit (hk : 4 ≤ k) (hb : 2 ≤ b) (hfit : 4*n + b ≤ k+3)
    (ht : t ≤ positionalLimit b n) : Constant k t := by
  obtain ⟨x, hx⟩ := (eventually_hits k t).exists
  exact hx.mp (hits_of_le_positionalLimit hk hb hfit ht x)

theorem positionalLimit_lt_of_not_constant (hk : 4 ≤ k) (hb : 2 ≤ b)
    (hfit : 4*n + b ≤ k+3) (ht : ¬ Constant k t) : positionalLimit b n < t :=
  lt_of_not_ge fun h => ht (constant_of_le_positionalLimit hk hb hfit h)

theorem positionalLimit_lt_firstMissing (hk : 4 ≤ k) (hb : 2 ≤ b)
    (hfit : 4*n + b ≤ k+3) : positionalLimit b n < firstMissing k :=
  positionalLimit_lt_of_not_constant hk hb hfit (firstMissing_isLeast k).1

private theorem le_positionalLimit_of_lt_power (ht : t < b^n) : t ≤ positionalLimit b n := by
  cases n with
  | zero => simp [positionalLimit] at *; omega
  | succ n =>
    unfold positionalLimit
    rw [Finset.sum_range_succ]
    exact ht.le.trans (Nat.le_add_left _ _)

theorem hits_of_lt_power (hk : 4 ≤ k) (hb : 2 ≤ b) (hfit : 4*n + b ≤ k+3)
    (ht : t < b^n) (x : ℕ) : Hits k x t :=
  hits_of_le_positionalLimit hk hb hfit (le_positionalLimit_of_lt_power ht) x

theorem constant_of_lt_power (hk : 4 ≤ k) (hb : 2 ≤ b) (hfit : 4*n + b ≤ k+3)
    (ht : t < b^n) : Constant k t :=
  constant_of_le_positionalLimit hk hb hfit (le_positionalLimit_of_lt_power ht)

theorem power_le_of_not_constant (hk : 4 ≤ k) (hb : 2 ≤ b) (hfit : 4*n + b ≤ k+3)
    (ht : ¬ Constant k t) : b^n ≤ t :=
  le_of_not_gt fun h => ht (constant_of_lt_power hk hb hfit h)

theorem power_le_firstMissing (hk : 4 ≤ k) (hb : 2 ≤ b) (hfit : 4*n + b ≤ k+3) :
    b^n ≤ firstMissing k :=
  power_le_of_not_constant hk hb hfit (firstMissing_isLeast k).1

end RationalExpressions.Consecutive
