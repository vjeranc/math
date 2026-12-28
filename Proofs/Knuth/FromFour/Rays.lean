import Proofs.Knuth.FromFour.Cancellation

/-! Extract every Taylor coefficient, scaled by any integral power of two,
as an exact difference of two limiting phases. -/
namespace Knuth
open Filter Real Finset
open scoped Topology
noncomputable section

def coeff (C H : ℝ) (j : ℕ) := C * H^j / j.factorial

def magnify (C H b : ℝ) (d n m : ℕ) := C * (b^n)^d * Real.exp (H / b^(n+m))

variable {b H : ℝ} {d : ℕ}

private theorem taylor_scaled (hb : 1 < b) (hH : H ≠ 0) (C : ℝ) (d : ℕ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (m : ℕ → ℕ) :
    Tendsto (fun r => magnify C H b d (n r) (m r) -
        ∑ j ∈ range (d+1), term b (coeff C H) d (n r) (m r) j) atTop (𝓝 0) := by
  let t (r : ℕ) := H / b^(n r + m r)
  have ht : Tendsto t atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hb).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_right (n i) (m i)) hn)).const_div_atTop _
  let R (x : ℝ) := (Real.exp x - ∑ j ∈ range (d+1), x^j / j.factorial) / x^d
  have hR : Tendsto (fun r => R (t r)) atTop (𝓝 0) :=
    (Real.exp_sub_sum_range_succ_isLittleO_pow d).tendsto_div_nhds_zero.comp ht
  have hpos : 0 < b := by linarith
  have hmain : Tendsto (fun r => C*H^d / (b^(m r))^d * R (t r)) atTop (𝓝 0) := by
    have hg := hR.abs.const_mul |C*H^d|
    rw [abs_zero,mul_zero] at hg
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun _ => dist_nonneg) (fun r => ?_)
    rw [Real.dist_eq,sub_zero,abs_mul,abs_div,abs_of_pos (by positivity : 0 < (b^(m r))^d)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (abs_nonneg _) (one_le_pow₀ (one_le_pow₀ hb.le))) (abs_nonneg _)
  refine hmain.congr fun r => ?_
  have hsum : (∑ j ∈ range (d+1), term b (coeff C H) d (n r) (m r) j) =
      C*(b^(n r))^d * ∑ j ∈ range (d+1), (t r)^j / j.factorial := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold term coeff t
    rw [div_pow]
    ring
  rw [hsum, magnify, ← mul_sub]
  change _ = _ * (Real.exp (t r) - _)
  have htne : t r ≠ 0 := by unfold t; exact div_ne_zero hH (by positivity)
  have hmul : C*H^d / (b^(m r))^d = C*(b^(n r))^d * (t r)^d := by
    unfold t
    rw [pow_add,div_pow,mul_pow]
    field_simp
  rw [hmul]
  unfold R
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ htne)]

private theorem top_term (C H : ℝ) (hb : 0 < b) (d n m : ℕ) :
    term b (coeff C H) d n m d = coeff C H d / (b^m)^d := by
  unfold term
  rw [pow_add,mul_pow]
  field_simp

theorem isolate (hb : 1 < b) (hH : H ≠ 0) (C : ℝ) (hd : 0 < d) :
    ∃ (n m : ℕ → ℕ) (z : ℕ → ℤ), Tendsto n atTop atTop ∧
      Tendsto (fun r => magnify C H b d (n r) 0 - magnify C H b d (n r) (m r) - z r)
        atTop (𝓝 (coeff C H d)) := by
  have hp : 0 < b := by linarith
  obtain ⟨n,m,z,hn,hm,hc⟩ := cancelling_sequences hp (coeff C H) d
  refine ⟨n,m,z,hn,?_⟩
  have top : Tendsto (fun r => coeff C H d / (b^(m r))^d) atTop (𝓝 0) := by
    have ht := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hb hd.ne')).comp hm).const_div_atTop
      (coeff C H d)
    simpa only [Function.comp_apply,← pow_mul,Nat.mul_comm d] using ht
  have h₁ := taylor_scaled hb hH C d hn (fun _ => 0)
  have h₂ := taylor_scaled hb hH C d hn m
  have h := ((((h₁.sub h₂).add hc).sub top).add_const (coeff C H d))
  simp only [sub_zero,add_zero,zero_add] at h
  refine h.congr fun r => ?_
  rw [sum_range_succ, sum_range_succ, top_term C H hp, top_term C H hp, pow_zero,
    one_pow, div_one]
  ring

def Seen (z : ℝ) := ∃ x ∈ phases, ∃ y ∈ phases, x-y=z

private theorem seen_limit {u v : ℕ → ℝ} {k a : ℕ → ℤ} {t z : ℝ}
    (hu : ∀ i, u i ∈ phases) (hv : ∀ i, v i ∈ phases)
    (hu' : Tendsto u atTop (𝓝 t)) (hv' : Tendsto v atTop (𝓝 t)) (hk : Tendsto k atTop atTop)
    (hz : Tendsto (fun i => exp₂ (k i) * exp₂ (u i) -
      exp₂ (k i) * exp₂ (v i) - a i) atTop (𝓝 z)) : Seen z := by
  let w (i : ℕ) := exp₂ (k i) * exp₂ (v i)
  obtain ⟨p,_,φ,hφ,hp⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun i => Int.fract (w i)) (fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have ht := hφ.tendsto_atTop
  have h₁ := fiber_limit (t:=v ∘ φ) (k:=k ∘ φ) (a:=fun i => ⌊w (φ i)⌋)
    (fun i => hv _) (hv'.comp ht) (hk.comp ht) hp
  have h₂ : Fiber t (z+p) := by
    apply fiber_limit (t:=u ∘ φ) (k:=k ∘ φ) (a:=fun i => a (φ i) + ⌊w (φ i)⌋)
      (fun i => hu _) (hu'.comp ht) (hk.comp ht)
    refine ((hz.comp ht).add hp).congr fun i => ?_
    simp only [Function.comp_apply,Int.fract,w,Int.cast_add]
    ring
  refine ⟨_,h₂.2 0,_,h₁.2 0,?_⟩
  ring


private theorem mag_lift (t a : ℝ) (p d n m : ℕ) (l : ℤ) :
    magnify (exp₂ (t+l)) (log 2 * a) ((2:ℝ)^p) d n m =
      exp₂ (↑(l + (↑(p*n*d):ℤ))) * exp₂ (t + a / ((2:ℝ)^p)^(n+m)) := by
  unfold magnify
  rw [Int.cast_add,Int.cast_natCast,eadd,eadd t,eadd,enat,pow_mul,pow_mul]
  have H (y : ℝ) : exp₂ (a/y) = Real.exp (log 2 * a / y) := by
    rw [exp₂,Real.rpow_def_of_pos (by norm_num),mul_div_assoc]
  rw [H]
  ring

theorem ray_coefficient {t a : ℝ} {p : ℕ} (ha : a ≠ 0) (hp : 0 < p)
    (ray : ∀ n : ℕ, t + a / ((2:ℝ)^p)^n ∈ phases) (l : ℤ) (hd : 0 < d) :
    Seen (coeff (exp₂ (t+l)) (log 2*a) d) := by
  let b := (2:ℝ)^p
  have hb : 1 < b := one_lt_pow₀ (by norm_num) hp.ne'
  have hH := mul_ne_zero (Real.log_pos (by norm_num : (1:ℝ)<2)).ne' ha
  obtain ⟨n,m,z,hn,h⟩ := isolate hb hH (exp₂ (t+l)) hd
  let k := fun i => l + (↑(p*n i*d):ℤ)
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (r-l).toNat)] with i hi
    have hh := (Nat.le_mul_of_pos_left (n i) hp).trans (Nat.le_mul_of_pos_right _ hd)
    unfold k
    omega
  have hzero (s : ℕ → ℕ) :
      Tendsto (fun i => t+a/b^(n i+s i)) atTop (𝓝 t) := by
    have hx := ((tendsto_pow_atTop_atTop_of_one_lt hb).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_right (n i) (s i)) hn)).const_div_atTop a
    simpa using hx.const_add t
  apply seen_limit (a:=z) (fun i => ray (n i+0)) (fun i => ray (n i + m i))
    (hzero (fun _ => 0)) (hzero m) hk
  unfold b at h
  simp_rw [mag_lift] at h
  exact h

theorem ray_magnitudes {t a : ℝ} {p : ℕ} (ha : a ≠ 0) (hp : 0 < p)
    (ray : ∀ n : ℕ, t + a / ((2:ℝ)^p)^n ∈ phases) (l : ℤ) (hd : 0 < d) :
    Seen (coeff (exp₂ (t+l)) |log 2*a| d) := by
  obtain ⟨x,hx,y,hy,he⟩ := ray_coefficient ha hp ray l hd
  have eq : |x-y| = coeff (exp₂ (t+l)) |log 2*a| d := by
    rw [he,coeff,abs_div,abs_mul,abs_pow,abs_of_pos (ep _),abs_of_nonneg (by positivity :
      0 ≤ (d.factorial:ℝ))]
    rfl
  rw [← eq]
  rcases le_total y x with h|h
  · exact ⟨x,hx,y,hy,(abs_of_nonneg (sub_nonneg.mpr h)).symm⟩
  · exact ⟨y,hy,x,hx,by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]⟩

end
end Knuth
