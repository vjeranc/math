import Proofs.Knuth.FromFour.Sublinear

/-! The quantitative target now involves only finite witnesses. -/
namespace Knuth.Box
open Finset Filter
noncomputable section

def prefixes (n : ℕ) := (grid (witnesses n) n).card

def SmallPrefixes : Prop :=
  ∀ᶠ n in atTop, (Nat.log 2 (24 * prefixes n))^32 ≤ n

theorem cover_phases (n : ℕ) :
    ∃ S : Finset ℤ, S.card ≤ 24 * prefixes n ∧
      ∀ x ∈ phases ∩ Set.Icc 0 6, cell n x ∈ S := by
  let W := grid (witnesses n) n
  let R := Icc (-1:ℤ) 6
  let A := (R ×ˢ W).image (fun p => p.2 + 2^n*p.1)
  have hc : A.card ≤ 8*W.card := card_image_le.trans (by rw [card_product];rfl)
  refine ⟨expand A,(expand_size _).trans ((Nat.mul_le_mul_right _ hc).trans_eq ?_),?_⟩
  · change 8*W.card*3 = 24*W.card
    ring
  intro x hx
  obtain ⟨t,ht,hd⟩ := Metric.mem_closure_iff.mp
    (Set.mem_iInter.mp hx.1 (n+1)) (width n) (width_pos _)
  rw [Real.dist_eq] at hd
  apply expand_mem (y:=t) _ hd
  have hw := width_le_one n
  have hh := abs_lt.mp hd
  have h₁ : -1 ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; linarith [hx.2.1])
  have h₂ : ⌊t⌋ < 7 := Int.floor_lt.mpr (by push_cast; linarith [hx.2.2])
  have hm : Int.fract t ∈ witnesses n := by
    obtain ⟨m,hm,hr,j,hj,he⟩ := ht
    refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,m,hm,hr,j+⌊t⌋,by omega,?_⟩
    rw [Int.cast_add,← sub_sub,he]
    rfl
  have eq : cell n (Int.fract t) = cell n t - 2^n*⌊t⌋ := by
    simpa [tail,cell] using cell_tail 0 n t
  exact mem_image.mpr ⟨(⌊t⌋,cell n (Int.fract t)),mem_product.mpr
    ⟨mem_Icc.mpr ⟨h₁,by omega⟩,entry (witness_unit n) hm n⟩,by simp [eq]⟩

theorem prefix_of_small (hs : SmallPrefixes) : PrefixBound := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨S,hc,hm⟩ := cover_phases n
  exact ⟨S,(Nat.pow_le_pow_left (Nat.log_mono_right hc) 32).trans (hN n hn),hm⟩

theorem no_small_prefixes : ¬ SmallPrefixes := fun h => not_prefixBound (prefix_of_small h)

theorem no_ray_sublinear (h : Sublinear) : NoRay := by
  intro t a p ha hp ray
  let b := (11/10:ℝ)
  have hb : 1 < b := by norm_num [b]
  have hb₀ : 0 < b := by linarith
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num [b] : 1 < 2/b^4)
  have H := h b hb
  obtain ⟨n,hn,hn'⟩ := ((ht.eventually (eventually_gt_atTop ((24*b^4)^4))).and
    ((tendsto_atTop_mono (f:=id) (fun i : ℕ => Nat.le_add_right i 4) tendsto_id).eventually H)).exists
  obtain ⟨S,hc,hm⟩ := cover_phases (n+4)
  have h₁ : (2:ℝ)^n ≤ (S.card:ℝ)^4 := by exact_mod_cast ray_count ha hp ray n S hm
  have h₂ : (S.card:ℝ) ≤ 24*b^(n+4) := by
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hn' (by norm_num)
  rw [div_pow (2:ℝ) (b^4),lt_div_iff₀ (by positivity)] at hn
  apply (not_le_of_gt hn)
  refine h₁.trans ((pow_le_pow_left₀ (by positivity) h₂ 4).trans_eq ?_)
  rw [pow_add,mul_pow, mul_pow,← pow_mul b 4 n, Nat.mul_comm 4 n,pow_mul]
  ring

theorem proper_of_sublinear (h : Sublinear) : phases ≠ Set.univ := by
  intro he
  exact no_ray_sublinear h 0 1 1 one_ne_zero (by decide) (by rw [he]; simp)

end
end Knuth.Box

namespace Knuth
open OMA.S_oeis_a242465

theorem no_ray_of_proper (h : phases ≠ Set.univ) : NoRay :=
  Box.no_ray_sublinear (Box.finite_sublinear h)

theorem one_four_of_ray (t a : ℝ) (p : ℕ) (ha : a ≠ 0) (hp : 0 < p)
    (ray : ∀ n : ℕ, t + a / ((2:ℝ)^p)^n ∈ phases) :
    ∀ n : ℕ, 0 < n → Reachable (n:ℝ) :=
  universal_of_full (by by_contra h; exact no_ray_of_proper h t a p ha hp ray)

/-- Quantitative compression rules out every gap in the set of phases. -/
theorem phases_full_of_compression (compress : Box.Sublinear → Box.SmallPrefixes) :
    phases = Set.univ := by
  by_contra h
  exact Box.no_small_prefixes (compress (Box.finite_sublinear h))

/-- Reduction to quantitative compression for the counts of finite witnesses.
The argument is supplied by `Knuth.Code.quantitative` in Proof.lean. -/
theorem one_four_of_compression
    (compress : Box.Sublinear → Box.SmallPrefixes) :
    ∀ n : ℕ, 0 < n → Reachable (n:ℝ) :=
  universal_of_full (phases_full_of_compression compress)

end Knuth
