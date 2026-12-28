import Proofs.Knuth.FromFour.Transfer
import Math.Knuth.Dynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.DSlope

/-!
A lift of the secant construction to real coordinates. We absorb a
translation by an integer into the magnifying exponent. A single
convergent sequence then determines every forward doubling.
-/
namespace Knuth
open Real Set Filter
open scoped Topology
noncomputable section

def exp₂ (t : ℝ) : ℝ := (2:ℝ)^t
def offset : ℝ := logb 2 (log 2)

theorem ep (x : ℝ) : 0 < exp₂ x := by unfold exp₂; positivity
theorem eadd (x y : ℝ) : exp₂ (x+y) = exp₂ x * exp₂ y :=
  rpow_add (by norm_num) _ _
theorem esub (x y : ℝ) : exp₂ (x-y) = exp₂ x / exp₂ y :=
  rpow_sub (by norm_num) _ _
theorem enat (k : ℕ) : exp₂ k = (2:ℝ)^k := rpow_natCast _ _
theorem econt : Continuous exp₂ := continuous_const_rpow (by norm_num)

def Tangent (x s : ℝ) :=
  ∃ (u v : ℕ → ℝ) (k : ℕ → ℤ),
    (∀ n, u n ∈ phases ∧ v n ∈ phases) ∧ Tendsto u atTop (𝓝 x) ∧
    Tendsto k atTop atTop ∧
    Tendsto (fun n => exp₂ (k n) * (v n-u n)) atTop (𝓝 (exp₂ s))

def states : Set Point :=
  {p | p.1 ∈ Ico 0 1 ∧ p.2 ∈ Ico 0 1 ∧ Tangent p.1 p.2}

def Fiber (x y : ℝ) := x ∈ phases ∧ ∀ j : ℕ, x + (2:ℝ)^j*y ∈ phases

def tails : Set ℝ := {y | ∃ x, Fiber x y}

def limits (S : Set ℝ) := {y | y ∈ closure (S \ {y})}

def increments : Set ℝ := Icc 0 1 ∩ limits tails

variable {x s y : ℝ}

theorem Tangent.normalize (h : Tangent x s) : (Int.fract x,Int.fract s) ∈ states := by
  obtain ⟨u,v,k,hp,hu,hk,hl⟩ := h
  refine ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,fun n => u n - ⌊x⌋,fun n => v n - ⌊x⌋,
    fun n => k n - ⌊s⌋,?_,hu.sub_const _,?_,?_⟩
  · intro n
    simpa [sub_eq_add_neg] using And.intro (phases_add (hp n).1 (-⌊x⌋))
      (phases_add (hp n).2 (-⌊x⌋))
  · exact tendsto_atTop.2 fun z => (hk.eventually (eventually_ge_atTop (z+⌊s⌋))).mono
      fun n hn => by omega
  · change Tendsto _ _ (𝓝 (exp₂ (s - ⌊s⌋)))
    rw [esub]
    refine (hl.div_const (exp₂ ⌊s⌋)).congr fun n => ?_
    rw [Int.cast_sub, esub]
    ring

theorem Tangent.base (h : Tangent x s) : x ∈ phases := by
  obtain ⟨_,_,_,hp,hu,_⟩ := h
  exact phases_closed.mem_of_tendsto hu (Eventually.of_forall fun n => (hp n).1)

/-- The simultaneous translation at every forward doubling limit. -/
theorem fiber_limit {t : ℕ → ℝ} {k a : ℕ → ℤ}
    (ht : ∀ n, t n ∈ phases) (hx : Tendsto t atTop (𝓝 x)) (hk : Tendsto k atTop atTop)
    (hy : Tendsto (fun n => exp₂ (k n) * exp₂ (t n) - a n) atTop (𝓝 y)) :
    Fiber x y := by
  refine ⟨phases_closed.mem_of_tendsto hx (Eventually.of_forall ht),fun j => ?_⟩
  have hn : Tendsto (fun n => (k n).toNat + j) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hk.eventually (eventually_ge_atTop (b:ℤ))] with i hi
    omega
  apply transfer (a:=fun n => (2:ℤ)^j*a n) ht hx hn
  refine (hy.const_mul ((2:ℝ)^j)).congr' ?_
  filter_upwards [hk.eventually (eventually_ge_atTop 0)] with n h
  have he : exp₂ (k n) = (2:ℝ)^(k n).toNat := by
    conv_rhs => rw [← enat, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  rw [he,pow_add]
  push_cast
  unfold exp₂
  ring

private theorem gradient (x u v : ℝ) :
    exp₂ x * ((v-u) * dslope exp₂ 0 (v-u)) = exp₂ x * (exp₂ (v-u) - 1) := by
  have h := sub_smul_dslope exp₂ 0 (v-u)
  rw [sub_zero, smul_eq_mul, show exp₂ 0 = 1 by simp [exp₂]] at h
  rw [h]

theorem secant_limit {u v : ℕ → ℝ} {k : ℕ → ℤ}
    (hu : Tendsto u atTop (𝓝 x)) (hk : Tendsto k atTop atTop)
    (hl : Tendsto (fun n => exp₂ (k n) * (v n-u n)) atTop (𝓝 (exp₂ s))) :
    Tendsto v atTop (𝓝 x) ∧
    Tendsto (fun n => exp₂ (k n) * (exp₂ (v n) - exp₂ (u n)))
      atTop (𝓝 (exp₂ (s+x+offset))) := by
  have ht : Tendsto (fun n => exp₂ (k n)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp (tendsto_intCast_atTop_iff.mpr hk)
  have hz : Tendsto (fun n => v n - u n) atTop (𝓝 0) :=
    (hl.div_atTop ht).congr fun n => mul_div_cancel_left₀ _ (ep _).ne'
  have hv := hz.add hu
  rw [zero_add] at hv
  refine ⟨hv.congr fun n => sub_add_cancel _ _,?_⟩
  have hd : HasDerivAt exp₂ (log 2) 0 := by
    unfold exp₂
    simpa only [Real.rpow_zero, one_mul] using
      (Real.hasStrictDerivAt_const_rpow (by norm_num : (0:ℝ)<2) 0).hasDerivAt
  have H := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp hz
  rw [dslope_same,hd.deriv] at H
  have off : exp₂ offset = log 2 := Real.rpow_logb (by norm_num) (by norm_num)
    (Real.log_pos (by norm_num))
  rw [eadd,eadd,off]
  refine ((hl.mul (econt.continuousAt.tendsto.comp hu)).mul H).congr fun n => ?_
  simp only [Function.comp_apply]
  have hg := gradient (u n) (u n) (v n)
  rw [esub, mul_sub, mul_div_cancel₀ _ (ep _).ne', mul_one] at hg
  rw [← hg]
  ring


/-- For every zoom offset we get two points in the same fiber.
Their real difference is prescribed exactly, without taking it mod one. -/
theorem Tangent.pair (h : Tangent x s) (l : ℕ) :
    ∃ a ∈ Icc (0:ℝ) 1, Fiber x a ∧ Fiber x (a + exp₂ (s+x+offset) / (2:ℝ)^l) := by
  obtain ⟨u,v,k,hp,hu,hk,hl⟩ := h
  obtain ⟨hv,he⟩ := secant_limit hu hk hl
  let r (n : ℕ) := k n - (l:ℤ)
  let A (n : ℕ) := exp₂ (r n) * exp₂ (u n)
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [hk.eventually (eventually_ge_atTop (z+l))] with i hi
    unfold r
    omega
  obtain ⟨a,ha,φ,hφ,hA⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun n => Int.fract (A n)) (fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have ht := hφ.tendsto_atTop
  refine ⟨a,ha,fiber_limit (t:=u ∘ φ) (k:=r ∘ φ) (a:=fun n => ⌊A (φ n)⌋)
    (fun n => (hp _).1) (hu.comp ht) (hr.comp ht) hA,?_⟩
  apply fiber_limit (t:=v ∘ φ) (k:=r ∘ φ) (a:=fun n => ⌊A (φ n)⌋)
    (fun n => (hp _).2) (hv.comp ht) (hr.comp ht)
  refine (hA.add ((he.comp ht).div_const ((2:ℝ)^l))).congr fun n => ?_
  simp only [Function.comp_apply,Int.fract,A,r,Int.cast_sub,Int.cast_natCast,esub,enat]
  ring

theorem limits_of_pair {S : Set ℝ} {a b : ℕ → ℝ}
    (hu : ∀ i, a i ∈ S) (hv : ∀ i, b i ∈ S) (hne : ∀ i, a i ≠ b i)
    (ha : Tendsto a atTop (𝓝 y)) (hb : Tendsto b atTop (𝓝 y)) : y ∈ limits S := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,h₁,h₂⟩ := ((Metric.tendsto_nhds.mp ha ε hε).and
    (Metric.tendsto_nhds.mp hb ε hε)).exists
  by_cases h : a n = y
  · exact ⟨b n,⟨hv n,fun hh => hne n (h.trans (Eq.symm hh))⟩,by rwa [dist_comm]⟩
  exact ⟨a n,⟨hu n,h⟩,by rwa [dist_comm]⟩

/-- Compatibility for all subsequent shifts. This is the existence
statement required by the finite counting theorem. -/
theorem transport : Available states increments offset := by
  rintro ⟨x,s⟩ ⟨_,_,h⟩
  change Tangent x s at h
  choose a ha h₁ h₂ using h.pair
  let z := s+x+offset
  let b := fun i : ℕ => a i + exp₂ z / (2:ℝ)^i
  obtain ⟨y,hy,φ,hφ,ha'⟩ := isCompact_Icc.tendsto_subseq ha
  have ht := hφ.tendsto_atTop
  have hsmall := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
    ht).const_div_atTop (exp₂ z)
  have hb' : Tendsto (b ∘ φ) atTop (𝓝 y) := by simpa [Function.comp_def,b] using ha'.add hsmall
  have he : y ∈ limits tails := by
    apply limits_of_pair (S:=tails) (a:=a ∘ φ) (b:=b ∘ φ) (fun i => ⟨x,h₁ _⟩)
      (fun i => ⟨x,h₂ _⟩) _ ha' hb'
    intro i
    exact ne_of_lt (lt_add_of_pos_right _ (div_pos (ep z) (by positivity)))
  refine ⟨y,⟨hy,he⟩,fun j => ?_⟩
  have tg : Tangent (x + (2:ℝ)^j*y) (z+j) := by
    refine ⟨fun i => x+(2:ℝ)^j*a (φ i),fun i => x+(2:ℝ)^j*b (φ i),
      fun i => (φ i : ℤ),fun i => ⟨(h₁ _).2 _,(h₂ _).2 _⟩,
      (ha'.const_mul _).const_add _, tendsto_natCast_atTop_atTop.comp ht,?_⟩
    refine tendsto_const_nhds.congr fun i => ?_
    rw [Int.cast_natCast,enat,eadd,enat]
    unfold b
    field_simp
    ring
  have ht₁ : Int.fract (x + tail j y) = Int.fract (x + (2:ℝ)^j*y) := by
    change Int.fract (x + ((2:ℝ)^j*y - ⌊(2:ℝ)^j*y⌋)) = _
    rw [← add_sub_assoc, Int.fract_sub_intCast]
  change (Int.fract (x + tail j y),Int.fract z) ∈ states
  have ht₂ : Int.fract (z+j) = Int.fract z := by
    rw [← Int.cast_natCast,Int.fract_add_intCast]
  rw [ht₁,← ht₂]
  exact tg.normalize

end
end Knuth
