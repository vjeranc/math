import Proofs.Knuth.FromFour.Boxes

/-! A gap in the phase set forces gaps at all sufficiently fine scales,
uniformly in the location of the interval. -/
namespace Knuth.Box
open Real Set Filter
open scoped Topology
noncomputable section

def swing (k : ℕ) (x : ℝ) := x + (2:ℝ)^k * exp₂ x

private theorem swing_gap {z : ℝ} (hz : z ∉ phases) :
    ∃ k₀ : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ k ≥ k₀, ∀ x ∈ phases ∩ Icc (-1) 3,
      ∀ b : ℤ, ε ≤ |swing k x - (z+b)| := by
  by_contra! h
  choose k hk x hx b hb using fun n => h n (width n) (width_pos _)
  obtain ⟨t,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (fun i => (hx i).2)
  have he : Tendsto (fun n => swing (k n) (x n) - (z+b n)) atTop (𝓝 0) := by
    have hh : Tendsto width atTop (𝓝 0) :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (hb n).trans hn
  have hp := hφ.tendsto_atTop
  have hK : Tendsto (k ∘ φ) atTop atTop := (tendsto_atTop_mono hk tendsto_id).comp hp
  have hT : t+(z-t) ∈ phases := by
    apply transfer (t:=x ∘ φ) (k:=k ∘ φ) (a:=b ∘ φ) (fun n => (hx _).1) ht hK
    have H := ((he.comp hp).add_const z).sub ht
    rw [zero_add] at H
    exact H.congr fun i => by simp only [Function.comp_apply,swing,exp₂]; ring
  exact hz (by simpa using hT)

private theorem delta_exp (u v : ℝ) :
    (v-u)*log 2 * exp₂ u ≤ exp₂ v - exp₂ u := by
  have hh := log_le_sub_one_of_pos (ep (v-u))
  rw [exp₂,log_rpow (by norm_num)] at hh
  have h : (v-u)*log 2 + 1 ≤ exp₂ v / exp₂ u := by
    rw [← esub,exp₂]
    linarith
  rw [le_div_iff₀ (ep _)] at h
  linarith

private theorem swing_lower {u v : ℝ} (k : ℕ) (hu : 0 ≤ u) (hv : u ≤ v) :
    (2:ℝ)^k * (v-u) ≤ 2 * (swing k v - swing k u) := by
  have hh : 1/2 ≤ log 2 := by
    have H := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at H
    linarith
  have h : 1 ≤ exp₂ u := one_le_rpow (by norm_num) hu
  have e : v-u ≤ 2*(exp₂ v-exp₂ u) := by
    nlinarith [delta_exp u v,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hv),
      le_mul_of_one_le_right (show 0 ≤ (v-u)*log 2 from
        mul_nonneg (sub_nonneg.mpr hv) (by linarith)) h]
  unfold swing
  linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ (2:ℝ)^k by positivity)]

private theorem swing_upper {u v e : ℝ} (k : ℕ) (hv : v ≤ 3) (hd : v-u ≤ e) (he : 0 ≤ e) :
    swing k v - swing k u ≤ 9 * (2:ℝ)^k * e := by
  have hk : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have h : exp₂ v ≤ 8 := by
    have H := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hv
    norm_num at H
    exact H
  have hh : (v-u)*log 2 ≤ e := by
    have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
    nlinarith [mul_le_mul_of_nonneg_right hd hp.le,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) he]
  have h' : exp₂ v-exp₂ u ≤ 8*e := by
    nlinarith [delta_exp v u,mul_le_mul_of_nonneg_right hh (ep v).le,
      mul_le_mul_of_nonneg_left h he]
  unfold swing
  linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ (2:ℝ)^k by positivity),
    mul_le_mul_of_nonneg_right hk he]

def Holes (J : ℕ) (D : ℝ) : Prop :=
  ∀ j ≥ J, ∀ t : ℝ, ∃ u ∈ Icc t (t+D*width j), ∀ v ∈ phases, 2*width j < |v-u|

theorem holes (h : phases ≠ univ) : ∃ J : ℕ, ∃ D : ℝ, 1 ≤ D ∧ Holes J D := by
  obtain ⟨z,hz⟩ := Set.nonempty_compl.mpr h
  obtain ⟨K,ε,hε,hg⟩ := swing_gap (z:=z) hz
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (18/ε) (by norm_num : (1:ℝ)<2)
  refine ⟨K+l+1, 2*2^l,by linarith [one_le_pow₀ (n:=l) (by norm_num : (1:ℝ) ≤ 2)],?_⟩
  intro j hj t
  let k := j-l
  have hjk : j = k+l := by unfold k; omega
  have hkk : K ≤ k := by omega
  have hkj : (2:ℝ)^k * width j * 2^l = 1 := by
    rw [width,hjk,pow_add]
    field_simp
  have he : 18 * (2:ℝ)^k * width j < ε := by
    rw [div_lt_iff₀ hε] at hl
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (2:ℝ)^l)
    linarith
  let a := Int.fract t
  let b := a + 2 * 2^l * width j
  have ha : 0 ≤ a := Int.fract_nonneg _
  have ha' : a < 1 := Int.fract_lt_one _
  have hw := width_pos j
  have hab : a ≤ b := by unfold b; linarith [show 0 < (2:ℝ)^l*width j by positivity]
  have hb : b ≤ 2 := by
    have hlk : l+1 ≤ j := by omega
    have hw' := width_anti hlk
    rw [width,width,pow_succ] at hw'
    have hh := mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ (2:ℝ)^l*2)
    rw [mul_inv_cancel₀ (by positivity)] at hh
    unfold b
    change (2:ℝ)^l*2*width j ≤ 1 at hh
    linarith
  have hc : Continuous (swing k) := continuous_id.add (continuous_const.mul econt)
  have hs : swing k a + 1 ≤ swing k b := by
    have hh := swing_lower k ha hab
    unfold b at hh ⊢
    linarith
  let q := ⌈swing k a - z⌉
  have hq : z+q ∈ Icc (swing k a) (swing k b) :=
    ⟨by unfold q; linarith [Int.le_ceil (swing k a-z)],
     by unfold q; linarith [Int.ceil_lt_add_one (swing k a-z)]⟩
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hab hc.continuousOn hq
  have ht : a + ⌊t⌋ = t := by unfold a Int.fract; ring
  refine ⟨u+⌊t⌋,⟨by linarith [hu.1],by unfold b at hu; linarith [hu.2]⟩,?_⟩
  intro v hv
  by_contra! hv'
  let w := v + (↑(-⌊t⌋):ℝ)
  rw [abs_le] at hv'
  have hw' : -(2*width j) ≤ w-u ∧ w-u ≤ 2*width j := by
    unfold w
    rw [Int.cast_neg]
    constructor <;> linarith
  have hsmall : width j ≤ 1/2 := by
    simpa [width,one_div] using width_anti (show 1 ≤ j by omega)
  have hu₃ : u ≤ 3 := by linarith [hu.2]
  have hw₃ : w ≤ 3 := by linarith [hu.2,hw'.2]
  have H := hg k hkk w ⟨phases_add hv _,by linarith [hu.1,hw'.1],hw₃⟩ q
  rw [← hu'] at H
  have hu₁ := swing_upper k hw₃ hw'.2 (by positivity)
  have hu₂ := swing_upper (u:=w) (v:=u) (e:=2*width j) k hu₃ (by linarith [hw'.1]) (by positivity)
  rcases le_abs.mp H with H|H <;> linarith

end
end Knuth.Box
