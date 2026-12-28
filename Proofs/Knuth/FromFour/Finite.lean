import Proofs.Knuth.FromFour.NoRay
import Mathlib.NumberTheory.Real.Irrational

namespace Knuth
open Real Set Filter OMA.S_oeis_a242465
open scoped Topology
noncomputable section

/-- It is enough here to work with a bounded set of lifts. -/
def FinitePhases := (phases ∩ Icc 0 1).Finite

theorem finite_two (hf : FinitePhases) : (phases ∩ Icc 0 2).Finite := by
  refine (Set.Finite.union hf (Set.Finite.image (fun z : ℝ => z+1) hf)).subset ?_
  intro x hx
  obtain ⟨hx,h₁,h₂⟩ := hx
  by_cases h : x ≤ 1
  · exact Or.inl ⟨hx,h₁,h⟩
  have hh : x-1 ∈ phases := by simpa [sub_eq_add_neg] using phases_add hx (-1)
  exact Or.inr ⟨x-1,⟨hh,by linarith,by linarith⟩,by ring⟩

private theorem clearable (hf : FinitePhases) {x y : ℝ} (h : Fiber x y) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : ℤ, y*d = z := by
  let f (n : ℕ) := Int.fract (x+(2:ℝ)^n*y)
  have he : MapsTo f univ (phases ∩ Icc 0 1) :=
    fun n _ => ⟨phases_fract (h.2 _),Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨i,_,j,_,hne,heq⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo he hf
  have aux (i j : ℕ) (hlt : i < j) (hh : f j = f i) :
      ∃ d : ℕ, 0 < d ∧ ∃ z : ℤ, y*d = z := by
    obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp hh
    have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    refine ⟨2^j-2^i,by omega,z,?_⟩
    rw [Nat.cast_sub hh.le]
    push_cast
    linarith
  exact (lt_or_gt_of_ne hne).elim (fun h => aux i j h heq.symm) (fun h => aux j i h heq)

private theorem common_den (s : Set ℝ) (hs : s.Finite)
    (h : ∀ y ∈ s, ∃ d : ℕ, 0 < d ∧ ∃ z : ℤ, y*d = z) :
    ∃ D : ℕ, 0 < D ∧ ∀ y ∈ s, ∃ z : ℤ, y*D = z := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨D,hD,hk⟩ := ih (fun y hy => h y (mem_insert_of_mem _ hy))
    obtain ⟨d,hd,z,hz⟩ := h x (mem_insert _ _)
    refine ⟨d*D, by positivity, fun y hy => ?_⟩
    rcases mem_insert_iff.mp hy with rfl|hy
    · exact ⟨z*D,by push_cast; rw [← mul_assoc,hz]⟩
    obtain ⟨u,hu⟩ := hk y hy
    exact ⟨u*d,by push_cast; rw [mul_comm (d:ℝ), ← mul_assoc,hu]⟩

private theorem all_clearable (hf : FinitePhases) (x : ℝ) :
    ∃ D : ℕ, 0 < D ∧ ∀ y ∈ Icc (0:ℝ) 1, Fiber x y → ∃ z : ℤ, y*D = z := by
  let S := {y | y ∈ Icc (0:ℝ) 1 ∧ Fiber x y}
  have hs : S.Finite := by
    apply ((finite_two hf).image (fun t => t-Int.fract x)).subset
    rintro y ⟨hy,hf'⟩
    have H := phases_add (hf'.2 0) (-⌊x⌋)
    rw [pow_zero,one_mul,Int.cast_neg] at H
    refine ⟨Int.fract x+y,⟨?_,?_,?_⟩,by ring⟩
    · convert H using 1
      unfold Int.fract
      ring
    · exact add_nonneg (Int.fract_nonneg _) hy.1
    · linarith [Int.fract_lt_one x,hy.2]
  obtain ⟨D,hD,H⟩ := common_den S hs (fun y hy => clearable hf hy.2)
  exact ⟨D,hD,fun _ hy ht => H _ ⟨hy,ht⟩⟩

private theorem integer_orbit {u : ℕ → ℝ} (hd : ∀ n, u (n+1) = 2*u n)
    (h : ∀ᶠ n in atTop, ∃ z : ℤ, |u n - z| < 1/4) :
    ∃ n : ℕ, ∃ z : ℤ, u n = z := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  choose z hz using fun i => hn (n+i) (Nat.le_add_right _ _)
  have he (i : ℕ) : u (n+i) - z i = (2:ℝ)^i * (u n - z 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have t := hz i
      have t' := hz (i+1)
      rw [abs_lt] at t t'
      rw [← add_assoc,hd] at t'
      have hi : z (i+1) = 2*z i := by
        have h₁ : (↑(z (i+1)):ℝ) < 2*z i+1 := by linarith
        have h₂ : (2:ℝ)*z i < z (i+1)+1 := by linarith
        have h₁' : z (i+1) < 2*z i+1 := by exact_mod_cast h₁
        have h₂' : 2*z i < z (i+1)+1 := by exact_mod_cast h₂
        omega
      rw [← add_assoc,hd,hi,pow_succ',Int.cast_mul,Int.cast_ofNat]
      linarith
  refine ⟨n,z 0,?_⟩
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt ((1/4)/|u n - z 0|) (by norm_num : (1:ℝ)<2)
  have hh := hz i
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^i)] at hh
  exact hh.not_ge ((div_lt_iff₀ hp).mp hi).le

theorem orbit_denominator {x : ℝ} (hx : x ∈ phases) {D : ℕ}
    (h : ∀ y ∈ Icc (0:ℝ) 1, Fiber x y → ∃ z : ℤ, y*D = z) :
    ∃ k : ℕ, ∃ z : ℤ, (2:ℝ)^k * exp₂ x * D = z := by
  let f (k : ℕ) := (2:ℝ)^k * exp₂ x
  refine integer_orbit (u:=fun k => f k*D) (fun k => by unfold f; rw [pow_succ]; ring) ?_
  by_contra he
  let B := {r : ℝ | ∀ m : ℤ, 1/4 ≤ |r*D - m|}
  have hc : IsClosed B := by
    rw [show B = ⋂ m : ℤ, {r : ℝ | 1/4 ≤ |r*D-m|} by ext; simp [B]]
    exact isClosed_iInter fun m =>
      isClosed_le continuous_const ((continuous_id.mul continuous_const).sub continuous_const).abs
  have ht : ∃ᶠ k in atTop, Int.fract (f k) ∈ (Icc 0 1 ∩ B) := by
    refine (not_eventually.mp he).mono fun k hh =>
      ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,fun m => ?_⟩
    by_contra! hlt
    apply hh
    refine ⟨⌊f k⌋*D + m,?_⟩
    rw [show f k*D - (↑(⌊f k⌋*D + m:ℤ):ℝ) = Int.fract (f k)*D - m by
      unfold Int.fract; push_cast; ring]
    exact hlt
  obtain ⟨y,⟨hy,hb⟩,φ,hφ,hp⟩ := (isCompact_Icc.inter_right hc).tendsto_subseq'
    (x:=fun k => Int.fract (f k)) ht
  have hF : Fiber x y := by
    apply fiber_limit (t:=fun _ => x) (k:=fun i => (φ i:ℤ)) (a:=fun i => ⌊f (φ i)⌋)
      (fun _ => hx) tendsto_const_nhds (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    simpa only [Function.comp_def,f,Int.fract,Int.cast_natCast,enat] using hp
  obtain ⟨m,hm⟩ := h y hy hF
  have H := hb m
  rw [hm,sub_self,abs_zero] at H
  norm_num at H


theorem rational_mantissa (hf : FinitePhases) {x : ℝ} (hx : x ∈ phases) :
    ∃ r : ℚ, exp₂ x = r := by
  obtain ⟨D,hD,hh⟩ := all_clearable hf x
  obtain ⟨n,z,hz⟩ := orbit_denominator hx hh
  exact ⟨(z:ℚ)/(2^n*D), by push_cast; field_simp; linarith⟩

private theorem unit_tail (hf : FinitePhases) {x y : ℝ} (hx : x ∈ phases)
    (hy : y ∈ Icc (0:ℝ) 1) (h : Fiber x y) : ∃ z : ℤ, y*↑(1:ℕ) = z := by
  by_cases h₁ : y = 0
  · exact ⟨0,by simp [h₁]⟩
  by_cases h₂ : y = 1
  · exact ⟨1,by simp [h₂]⟩
  have pos := lt_of_le_of_ne hy.1 (Ne.symm h₁)
  have lt := lt_of_le_of_ne hy.2 h₂
  have hxy := h.2 0
  rw [pow_zero,one_mul] at hxy
  obtain ⟨p,hp⟩ := rational_mantissa hf hx
  obtain ⟨q,hq⟩ := rational_mantissa hf hxy
  obtain ⟨d,hd,z,hz⟩ := clearable hf h
  have hpos : (0:ℝ) < z := hz ▸ mul_pos pos (by positivity)
  have hz' : 0 < z := by exact_mod_cast hpos
  have hirr : Irrational (exp₂ y) := by
    refine irrational_nrt_of_notint_nrt d (↑(2^z.toNat:ℕ)) ?_ ?_ hd
    · have he : y*d = (z.toNat:ℝ) := by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg hz'.le]
      unfold exp₂
      rw [← Real.rpow_mul_natCast (by norm_num),he,Real.rpow_natCast]
      push_cast
      rfl
    · rintro ⟨u,hu⟩
      have l : 1 < exp₂ y := one_lt_rpow (by norm_num) pos
      have r : exp₂ y < 2 := (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
        lt).trans_eq (by simp)
      rw [hu] at l r
      have l' : 1 < u := by exact_mod_cast l
      have r' : u < 2 := by exact_mod_cast r
      omega
  exfalso
  apply hirr
  refine ⟨q/p,?_⟩
  rw [Rat.cast_div,← hp,← hq,eadd,mul_div_cancel_left₀ _ (ep x).ne']

/-- If there are only finitely many phases, every mantissa is dyadic. -/
theorem dyadic (hf : FinitePhases) {x : ℝ} (hx : x ∈ phases) :
    ∃ k M : ℕ, 0 < M ∧ (2:ℝ)^k * exp₂ x = M := by
  obtain ⟨k,z,hz⟩ := orbit_denominator hx (fun y hy h => unit_tail hf hx hy h)
  rw [Nat.cast_one, mul_one] at hz
  have hp : (0:ℝ) < z := hz ▸ mul_pos (by positivity) (ep x)
  have ht : 0 < z := by exact_mod_cast hp
  exact ⟨k,z.toNat,by omega,by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg ht.le]⟩

end
end Knuth
