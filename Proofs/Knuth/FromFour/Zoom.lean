import Proofs.Knuth.FromFour.Secants
import Mathlib.Topology.DerivedSet

namespace Knuth
open Real Set Filter
open scoped Topology
noncomputable section

theorem limits_eq (S : Set ℝ) : limits S = derivedSet S := by
  ext x
  exact mem_closure_iff_clusterPt.trans accPt_principal_iff_clusterPt.symm

theorem compact_increments : IsCompact increments := by
  rw [increments, limits_eq]
  exact isCompact_Icc.inter_right (isClosed_derivedSet _)

theorem shift_tails {x : ℝ} (hx : x ∈ tails) (j : ℕ) (z : ℤ) :
    (2:ℝ)^j*x-z ∈ tails := by
  obtain ⟨t,ht,hy⟩ := hx
  refine ⟨t,ht,fun q => ?_⟩
  have H := phases_add (hy (q+j)) (-((2:ℤ)^q*z))
  rw [pow_add] at H
  push_cast at H
  convert H using 1
  ring

theorem invariant_increments : Invariant increments := by
  intro x hx j
  let f := fun y : ℝ => (2:ℝ)^j*y - (↑⌊(2:ℝ)^j*x⌋ : ℝ)
  have hc : Continuous f := (continuous_const.mul continuous_id).sub continuous_const
  have hi : Function.Injective f := by
    intro u v huv
    exact mul_left_cancel₀ (by positivity : (2:ℝ)^j ≠ 0) (sub_left_inj.mp huv)
  refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,?_⟩
  have h : x ∈ limits tails := hx.2
  rw [limits_eq] at h ⊢
  have hs : f '' tails ⊆ tails := by
    rintro _ ⟨y,hy,rfl⟩
    exact shift_tails hy j _
  exact derivedSet_mono _ _ hs (hc.image_derivedSet hi ⟨x,h,rfl⟩)

private theorem normalize_gap {b : ℝ} (hb : 1 < b) {δ : ℝ} (h : 0 < δ)
    (n : ℕ) (hs : δ < 1 / b^n) : ∃ k : ℕ, n ≤ k ∧ 1 ≤ b^k * δ ∧ b^k * δ ≤ b := by
  have hp : 0 < b := by linarith
  have ex : ∃ k : ℕ, 1 ≤ b^k * δ := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/δ) hb
    exact ⟨k,((div_lt_iff₀ h).mp hk).le⟩
  let k := Nat.find ex
  have hlo : 1 ≤ b^k*δ := Nat.find_spec ex
  have hnk : n < k := by
    by_contra! hkn
    have hh := hlo.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.le hkn) h.le)
    exact (not_lt_of_ge hh) (by rwa [mul_comm, ← lt_div_iff₀ (by positivity)])
  refine ⟨k,hnk.le,hlo,?_⟩
  have hm : b^(k-1)*δ < 1 := lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  calc
    _ = b * (b^(k-1)*δ) := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hm.le hp.le

/-- At every accumulation point one can zoom by powers of a prescribed
base to get a nonzero signed limiting displacement. -/
theorem zoom {S : Set ℝ} {w b : ℝ} (h : w ∈ limits S) (hb : 1 < b) :
    ∃ (y : ℕ → ℝ) (k : ℕ → ℕ) (a : ℝ), (∀ n, y n ∈ S) ∧ Tendsto y atTop (𝓝 w) ∧
      Tendsto k atTop atTop ∧ a ≠ 0 ∧ Tendsto (fun n => b^(k n)*(y n-w)) atTop (𝓝 a) := by
  have hp : 0 < b := by linarith
  have hex (n : ℕ) : ∃ y ∈ S, ∃ k : ℕ, n ≤ k ∧ 1 ≤ |b^k*(y-w)| ∧ |b^k*(y-w)| ≤ b := by
    obtain ⟨y,⟨hy,hne⟩,hd⟩ := Metric.mem_closure_iff.mp
      (show w ∈ closure (S \ {w}) from h) (1/b^n) (by positivity)
    rw [dist_comm, Real.dist_eq] at hd
    obtain ⟨k,hk,hl,hr⟩ := normalize_gap hb (abs_pos.mpr (sub_ne_zero.mpr hne)) n hd
    refine ⟨y,hy,k,hk,?_⟩
    rw [abs_mul,abs_of_pos (by positivity : 0 < b^k)]
    exact ⟨hl,hr⟩
  choose y hy k hk hl hu using hex
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun i => b^(k i)*(y i-w)) (fun i => abs_le.mp (hu i))
  have htop : Tendsto (k ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hk tendsto_id).comp hφ.tendsto_atTop
  have hne : 1 ≤ |a| := ge_of_tendsto ha.abs (Eventually.of_forall fun i => hl (φ i))
  refine ⟨y ∘ φ,k ∘ φ,a,fun _ => hy _,?_,htop,by intro h'; rw [h',abs_zero] at hne; norm_num at hne,ha⟩
  have hz := ha.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt hb).comp htop)
  have hh := hz.add_const w
  rw [zero_add] at hh
  refine hh.congr fun i => ?_
  simp only [Function.comp_apply,mul_div_cancel_left₀ _ (by positivity : b^(k (φ i)) ≠ 0),
    sub_add_cancel]

theorem states_nonempty (h : (phases ∩ Icc 0 1).Infinite) : states.Nonempty := by
  obtain ⟨x,_,hx⟩ := h.exists_accPt_of_subset_isCompact isCompact_Icc inter_subset_right
  have hx' : x ∈ limits phases := by
    rw [limits_eq]
    exact derivedSet_mono _ _ inter_subset_left hx
  have hbase := phases_closed.closure_subset (derivedSet_subset_closure phases
    (by rwa [limits_eq] at hx'))
  obtain ⟨y,k,a,hy,ht,hk,hne,ha⟩ := zoom hx' (by norm_num : (1:ℝ)<2)
  have hk' : Tendsto (fun n => (k n:ℤ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  rcases lt_or_gt_of_ne hne with hn|hn
  · have H : Tangent x (logb 2 (-a)) := by
      refine ⟨y,fun _ => x,fun n => (k n:ℤ),fun n => ⟨hy _,hbase⟩,ht,hk',?_⟩
      rw [show exp₂ (logb 2 (-a)) = -a from rpow_logb (by norm_num) (by norm_num) (by linarith)]
      exact ha.neg.congr fun i => by rw [Int.cast_natCast, enat]; ring
    exact ⟨_,H.normalize⟩
  · have H : Tangent x (logb 2 a) := by
      refine ⟨fun _ => x,y,fun n => (k n:ℤ),fun n => ⟨hbase,hy _⟩,tendsto_const_nhds,hk',?_⟩
      rw [show exp₂ (logb 2 a) = a from rpow_logb (by norm_num) (by norm_num) hn]
      simpa only [Int.cast_natCast,enat] using ha
    exact ⟨_,H.normalize⟩


/-- The standalone geometric-sequence obstruction from §3. -/
def NoRay : Prop :=
  ∀ (t a : ℝ) (p : ℕ), a ≠ 0 → 0 < p →
    (∀ n : ℕ, t + a / ((2:ℝ)^p)^n ∈ phases) → False

private theorem fixed_mod {w : ℝ} {p : ℕ} (h : ∃ z : ℤ, (2:ℝ)^p*w = w+z)
    (k : ℕ) : ∃ z : ℤ, ((2:ℝ)^p)^k*w = w+z := by
  obtain ⟨z,hz⟩ := h
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨z+(2:ℤ)^p*t,?_⟩
    rw [pow_succ', mul_assoc, ht, mul_add, hz]
    push_cast
    ring

private theorem fiber_lifts {y : ℝ} (hy : y ∈ tails) :
    ∃ x ∈ Icc (0:ℝ) 1, Fiber x y := by
  obtain ⟨x,hx,h⟩ := hy
  refine ⟨Int.fract x,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,phases_fract hx,fun j => ?_⟩
  have H := phases_add (h j) (-⌊x⌋)
  rw [Int.cast_neg] at H
  convert H using 1
  unfold Int.fract
  ring

theorem limits_fiber {w : ℝ} (hw : w ∈ limits tails) :
    ∃ x ∈ Icc (0:ℝ) 1, Fiber x w := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show w ∈ closure (tails \ {w}) from hw)
  choose x hx hb using fun n => fiber_lifts (hu n).1
  obtain ⟨r,hr,φ,hφ,hx'⟩ := isCompact_Icc.tendsto_subseq hx
  exact ⟨r,hr,phases_closed.mem_of_tendsto hx' (Eventually.of_forall fun i => (hb _).1),
    fun j => phases_closed.mem_of_tendsto (hx'.add
      ((ht.comp hφ.tendsto_atTop).const_mul ((2:ℝ)^j)))
      (Eventually.of_forall fun i => (hb _).2 j)⟩

/-- A periodic point even in the closure of the varying fibers would
produce a whole geometric sequence of phases. -/
theorem periodic_ray {w : ℝ} (hw : w ∈ limits tails) {p : ℕ} (hp : 0 < p)
    (hf : ∃ z : ℤ, (2:ℝ)^p*w = w+z) (nr : NoRay) : False := by
  obtain ⟨y,k,a,hy,_,hk,hne,ha⟩ := zoom hw (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hp.ne')
  choose x hx hb using fun i => fiber_lifts (hy i)
  obtain ⟨r,_,φ,hφ,hx'⟩ := isCompact_Icc.tendsto_subseq hx
  apply nr (r+w) a p hne hp
  intro n
  apply phases_closed.mem_of_tendsto ((hx'.add_const w).add
    ((ha.comp hφ.tendsto_atTop).div_const (((2:ℝ)^p)^n)))
  filter_upwards [(hk.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop n)] with i hi
  change n ≤ k (φ i) at hi
  let l := k (φ i) - n
  have he : l+n = k (φ i) := Nat.sub_add_cancel hi
  obtain ⟨z,hz⟩ := fixed_mod hf l
  have H := phases_add ((hb (φ i)).2 (p*l)) (-z)
  rw [Int.cast_neg, pow_mul] at H
  simp only [Function.comp_apply]
  have hdiv : ((2:ℝ)^p)^k (φ i)*(y (φ i)-w) / ((2:ℝ)^p)^n =
      ((2:ℝ)^p)^l * (y (φ i)-w) := by
    rw [← he,pow_add]
    field_simp
  rw [hdiv,mul_sub,hz]
  convert H using 1
  ring

theorem aperiodic (nr : NoRay) : Aperiodic increments := by
  intro w hw p hp he
  apply periodic_ray hw.2 hp _ nr
  exact ⟨⌊(2:ℝ)^p*w⌋,by unfold tail Int.fract at he; linarith⟩

theorem unit_increments (nr : NoRay) : increments ⊆ Ico (0:ℝ) 1 := by
  intro x hx
  refine ⟨hx.1.1,lt_of_le_of_ne hx.1.2 ?_⟩
  intro he
  subst x
  exact periodic_ray hx.2 (by decide : 0 < 1) ⟨1,by norm_num⟩ nr

end
end Knuth
