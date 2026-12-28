import Proofs.Knuth.FromFour.Rectangle

/-! A finite weighted counting inequality. If every allowed product
is small, the sum of slightly fractional powers of product weights is
uniformly bounded. This is where correlations between moves are allowed. -/
namespace Knuth.Box
open Finset Real
noncomputable section
open Classical

variable {r : ℕ} {e M A : ℝ}

private theorem mix (he : 0 < e) (he' : e < 1/2) (hM : 1 ≤ M)
    (s : Finset (Word r)) (w : Word r → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hm : ∑ v ∈ s, w v ≤ 1) (hs : ∑ v ∈ s, √(w v) ≤ M) :
    ∑ v ∈ s, (w v) ^ (1-e) ≤ M ^ (2*e) := by
  have hp := zero_lt_one.trans_le hM
  have p : 0 ≤ 1-2*e := by linarith
  have q : 0 ≤ 2*e := by positivity
  have aux (v : Word r) : (w v) ^ (1-e) / M^(2*e) ≤
      (1-2*e)*w v + (2*e)*(√(w v)/M) := by
    have H := geom_mean_le_arith_mean2_weighted p q (hw v)
      (div_nonneg (sqrt_nonneg (w v)) hp.le) (by ring)
    rw [div_rpow (sqrt_nonneg _) hp.le,sqrt_eq_rpow, ← Real.rpow_mul (hw _),
      ← mul_div_assoc, ← rpow_add_of_nonneg (hw _) p (by positivity),
      show 1 - 2*e + 1/2*(2*e) = 1-e by ring] at H
    rwa [sqrt_eq_rpow]
  rw [← div_le_one (by positivity : 0 < M^(2*e)), sum_div]
  refine (sum_le_sum (s:=s) (fun v _ => aux v)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_div]
  nlinarith [mul_le_mul_of_nonneg_left hm p,
    mul_le_mul_of_nonneg_left ((div_le_one hp).mpr hs) q]

private theorem deficit (he : 0 < e) (he' : e < 1/2) (hM : 1 ≤ M)
    (s : Finset (Word r)) (w : Word r → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hm : (∑ v ∈ s, w v) + e*s.card ≤ 1) :
    ∑ v ∈ s, (w v) ^ (1-e) ≤ M ^ (2*e) := by
  have aux (v : Word r) : (w v) ^ (1-e) ≤ w v + e := by
    have H := geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1-e) he.le
      (hw v) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one,mul_one] at H
    nlinarith [hw v]
  refine (sum_le_sum (s:=s) (fun v _ => aux v)).trans (le_trans ?_ (one_le_rpow hM (by positivity)))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ e]
  exact hm

def Prob (T : Fin r → Finset ℤ) (p : Fin r → ℤ → ℝ) : Prop :=
  (∀ i k, 0 ≤ p i k) ∧ ∀ i, ∑ k ∈ T i, p i k ≤ 1

def joint (p : Fin r → ℤ → ℝ) (v : Word r) := ∏ i, p i (v i)

def Budget (r : ℕ) (A M e : ℝ) : Prop :=
  ∀ (T : Fin r → Finset ℤ) (p : Fin r → ℤ → ℝ) (s : Finset (Word r)),
    Prob T p → s ⊆ Fintype.piFinset T → (s.card:ℝ) ≤ A →
    (∀ H : Fin r → Finset ℤ, Fintype.piFinset H ⊆ s → ((Fintype.piFinset H).card:ℝ) + 1 ≤ M) →
    ∑ v ∈ s, (joint p v)^(1-e) ≤ M^(2*e)

theorem exists_budget (r : ℕ) (hA : 1 ≤ A) (hM : 1 ≤ M) :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ Budget r A M e := by
  have ha := zero_lt_one.trans_le hA
  let δ := (1/A)^2
  have hd : 0 < δ := by unfold δ; positivity
  let e := min (1/4:ℝ) (δ^r/A)
  have he : 0 < e := by unfold e; positivity
  have he' : e < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  have heA : e*A ≤ δ^r := (le_div_iff₀ ha).mp (min_le_right _ _)
  refine ⟨e,he,he',?_⟩
  intro T p s hp hsub hcard hrect
  let R := Fintype.piFinset T
  let w := joint p
  have hw (v : Word r) : 0 ≤ w v := prod_nonneg (fun _ _ => hp.1 _ _)
  have hmass : ∑ v ∈ R, w v ≤ 1 := by
    unfold R w joint
    rw [← prod_univ_sum T p]
    exact prod_le_one₀ (fun i _ => sum_nonneg (fun k _ => hp.1 i k)) (fun i _ => hp.2 i)
  have mass (B : Finset (Word r)) (h : B ⊆ R) : ∑ v ∈ B, w v ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hw i)).trans hmass
  let H := fun i => (T i).filter (fun k => δ ≤ p i k)
  let B := Fintype.piFinset H
  by_cases hb : B ⊆ s
  · have hsmall (v : Word r) (hv : v ∈ s) (hv' : v ∉ B) : √(w v) ≤ 1/A := by
      have h : ¬ ∀ i, δ ≤ p i (v i) := fun h =>
        hv' (Fintype.mem_piFinset.mpr fun i =>
          mem_filter.mpr ⟨Fintype.mem_piFinset.mp (hsub hv) i,h i⟩)
      push Not at h
      obtain ⟨i,hi⟩ := h
      apply sqrt_le_iff.mpr
      refine ⟨by positivity,le_trans ?_ hi.le⟩
      unfold w joint
      rw [← mul_prod_erase univ _ (mem_univ i)]
      apply mul_le_of_le_one_right (hp.1 _ _)
      refine prod_le_one₀ (fun _ _ => hp.1 _ _) fun j _ => ?_
      exact (single_le_sum (f:=p j) (fun k _ => hp.1 j k)
        (Fintype.mem_piFinset.mp (hsub hv) j)).trans (hp.2 j)
    apply mix he he' hM s w hw (mass s hsub)
    have one (v : Word r) (hv : v ∈ s) : √(w v) ≤ 1 :=
      sqrt_le_one.mpr ((single_le_sum (f:=w) (fun k _ => hw k) hv).trans (mass s hsub))
    rw [← sum_filter_add_sum_filter_not s (fun v => v ∈ B)]
    have lo := sum_le_card_nsmul (s.filter (fun v => v ∈ B)) (fun v => √(w v)) 1
      (fun v hv => one v (mem_filter.mp hv).1)
    have hi := sum_le_card_nsmul (s.filter (fun v => v ∉ B)) (fun v => √(w v)) (1/A)
      (fun v hv => hsmall v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
    rw [nsmul_eq_mul,mul_one] at lo
    rw [nsmul_eq_mul,← mul_div_assoc,mul_one] at hi
    have lo' : ((s.filter (fun v => v ∈ B)).card:ℝ) ≤ B.card :=
      Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
    have hi' : ((s.filter (fun v => v ∉ B)).card:ℝ) / A ≤ 1 :=
      (div_le_one ha).mpr ((Nat.cast_le.mpr (card_filter_le _ _)).trans hcard)
    exact (add_le_add (lo.trans lo') (hi.trans hi')).trans (hrect H hb)
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hb
  have hc := fun i => mem_filter.mp (Fintype.mem_piFinset.mp hv i)
  have hvR : v ∈ R := Fintype.mem_piFinset.mpr (fun i => (hc i).1)
  have hl : δ^r ≤ w v := by
    have H' := prod_le_prod₀ (s:=univ) (fun _ _ => hd.le) (fun i _ => (hc i).2)
    simpa [w,joint] using H'
  have hm := mass (insert v s) (insert_subset hvR hsub)
  rw [sum_insert hv'] at hm
  apply deficit he he' hM s w hw
  linarith [mul_le_mul_of_nonneg_left hcard he.le]

end
end Knuth.Box
