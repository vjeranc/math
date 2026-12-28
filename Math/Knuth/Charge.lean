import Math.Knuth.Prediction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Intervals

/-! A decoder can put a large weight on a single predicted child
and still afford a uniform lower bound on every other child. -/
namespace Knuth.Code
open Finset Real Filter
noncomputable section
open Classical

def toll (δ η : ℝ) (D : ℕ) (p : ℝ) (bad : Prop) : ℝ :=
  if bad then exp (-η) * p^D else p^δ

structure Tariff (δ η : ℝ) (D : ℕ) : Prop where
  hd : 0 < δ
  hd' : δ ≤ 1
  he : 0 < η
  pos : 0 < D
  pay : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∃ b : ℝ, 0 ≤ b ∧ p^δ + b*(1-p) ≤ 1 ∧
    ∀ q : ℝ, 0 ≤ q → q ≤ 1-p → exp (-η) * q^D ≤ b*q

variable {δ η p : ℝ} {D : ℕ}

theorem tariff_exists (hd : 0 < δ) (hd' : δ < 1) (he : 0 < η) :
    ∃ D, Tariff δ η D := by
  let c := exp (-η)
  have hc : c < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc' : 0 < c := Real.exp_pos _
  let t := (1-c) ^ δ⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have ht' : t ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by positivity)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1-t)
    (by linarith : 1-t < 1)
  obtain ⟨d,h⟩ := (hlim.eventually (gt_mem_nhds hd)).exists
  refine ⟨d+1,hd,hd'.le,he,Nat.succ_pos d,fun p hp hp' => ?_⟩
  by_cases hpt : p ≤ t
  · have H := Real.rpow_le_rpow hp hpt hd.le
    unfold t at H
    rw [← Real.rpow_mul (by linarith),inv_mul_cancel₀ hd.ne',Real.rpow_one] at H
    refine ⟨c,hc'.le,by nlinarith,fun q hq hq' => ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hq (by linarith) (by omega)) hc'.le
  have H := Real.geom_mean_le_arith_mean2_weighted hd.le (by linarith : 0 ≤ 1-δ)
    hp zero_le_one (by ring)
  rw [Real.one_rpow,mul_one] at H
  refine ⟨δ,hd.le,by linarith,fun q hq hq' => ?_⟩
  rw [pow_succ,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hq
  have Hq := pow_le_pow_left₀ hq (show q ≤ 1-t by linarith) d
  exact (mul_le_of_le_one_left (pow_nonneg hq d) hc.le).trans (Hq.trans h.le)

theorem Tariff.positive (_h : Tariff δ η D) (hp : 0 < p) (b : Prop) :
    0 < toll δ η D p b := by unfold toll; split <;> positivity

theorem Tariff.top (h : Tariff δ η D) (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Prop) :
    toll δ η D p b ≤ p^δ := by
  unfold toll
  split
  · apply (mul_le_of_le_one_left (pow_nonneg hp D)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.he)).le).trans
    apply (pow_le_of_le_one hp hp' h.pos.ne').trans
    exact Real.self_le_rpow_of_le_one hp hp' h.hd'
  exact le_rfl

theorem Tariff.total {α : Type} (h : Tariff δ η D) (S : Finset α) (w : α → ℝ)
    (bad : α → Prop) (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i ≤ 1)
    (uniq : ∀ i ∈ S, ∀ j ∈ S, ¬bad i → ¬bad j → i = j) :
    ∑ i ∈ S, toll δ η D (w i) (bad i) ≤ 1 := by
  have one (i) (hi : i ∈ S) : w i ≤ 1 := (single_le_sum hw hi).trans hs
  by_cases H : ∃ i ∈ S, ¬bad i
  · obtain ⟨i,hi,hb⟩ := H
    obtain ⟨b,hb₀,hb₁,hb₂⟩ := h.pay _ (hw i hi) (one i hi)
    have hsum : ∑ j ∈ S.erase i, w j ≤ 1 - w i := by
      rw [← add_sum_erase _ _ hi] at hs
      linarith
    have H (j) (hj : j ∈ S.erase i) : toll δ η D (w j) (bad j) ≤ b*w j := by
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have hh : bad j := by_contra fun hn => hne (uniq j hj' i hi hn hb)
      rw [toll,ite_eq_left hh]
      exact hb₂ _ (hw _ hj') ((single_le_sum (f:=w)
        (fun k hk => hw _ (mem_of_mem_erase hk)) hj).trans hsum)
    rw [← add_sum_erase _ _ hi,toll,ite_eq_right hb]
    apply le_trans (add_le_add_right (sum_le_sum H) _)
    rw [← mul_sum]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hsum hb₀) _).trans hb₁
  push Not at H
  refine (sum_le_sum (s:=S) ?_).trans hs
  intro i hi
  rw [toll,ite_eq_left (H i hi)]
  exact (mul_le_of_le_one_left (pow_nonneg (hw i hi) _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.he)).le).trans
    (pow_le_of_le_one (hw i hi) (one i hi) h.pos.ne')

end
end Knuth.Code
