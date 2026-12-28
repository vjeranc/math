import Proofs.Knuth.FromFour.Rate

/-! Digit restrictions for finite reachable integers, away from both ends
of the binary expansion. This uses the integer roots of each witness. -/
namespace Knuth.Box
open Real Set Filter OMA.S_oeis_a242465
open scoped Topology
noncomputable section

def witnesses (n : ℕ) := Icc (0:ℝ) 1 ∩ level n

theorem witness_unit (n : ℕ) : UnitSet (witnesses n) := fun _ h => h.1

theorem witness_mono {m n : ℕ} (hmn : m ≤ n) : witnesses n ⊆ witnesses m := by
  rintro t ⟨ht,M,hM,hr,j,hj,he⟩
  exact ⟨ht,M,hM,hr,j,by omega,he⟩

private theorem middle_move {s : ℕ → ℕ} {u : ℕ → ℝ} {x y : ℝ} (j : ℕ)
    (hu : ∀ i, u i ∈ witnesses (s i + j))
    (hx : Tendsto u atTop (𝓝 x)) (hs : Tendsto s atTop atTop)
    (hy : Tendsto (fun i => tail (s i) (exp₂ (u i))) atTop (𝓝 y)) :
    x + (2:ℝ)^j*y ∈ phases := by
  choose M hM hr a ha he using fun i => (hu i).2
  let z (i : ℕ) := exp₂ (u i + (s i:ℝ) + (j:ℝ))
  let r (i : ℕ) := (a i - s i - j).toNat
  have H (i : ℕ) : z i = logb 2 (M i) / (2:ℝ)^(r i) := by
    have hh : (r i:ℤ) = a i - s i - j := by
      unfold r
      have := ha i
      omega
    have he' : u i + (s i:ℝ) + (j:ℝ) = height (M i) - (r i:ℝ) := by
      rw [← Int.cast_natCast (r i),hh,← he i]
      push_cast
      ring
    have hl := Real.logb_pos (by norm_num : (1:ℝ) < 2)
      (show (1:ℝ) < M i by exact_mod_cast hM i)
    unfold z
    rw [he',esub,enat,height,exp₂,rpow_logb (by norm_num) (by norm_num) hl]
  have htop : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      ((hx.add_atTop (tendsto_natCast_atTop_iff.mpr hs)).atTop_add (tendsto_const_nhds (x:=(j:ℝ))))
  let B (i : ℕ) := (2:ℤ)^j*cell (s i) (exp₂ (u i)) + s i + j
  apply phase_after_roots (M:=M) (a:=B) (fun i => ⟨hM i,hr i⟩) H htop
  apply (hx.add (hy.const_mul ((2:ℝ)^j))).congr
  intro i
  have hz : logb 2 (z i) = u i + s i + j :=
    logb_rpow (by norm_num) (by norm_num)
  rw [hz]
  unfold z B cell tail Int.fract
  rw [eadd,eadd,enat,enat]
  push_cast
  ring

theorem middle_limit {s t : ℕ → ℕ} {u : ℕ → ℝ} {x y : ℝ}
    (hu : ∀ i, u i ∈ witnesses (s i + t i))
    (hx : Tendsto u atTop (𝓝 x)) (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (hy : Tendsto (fun i => tail (s i) (exp₂ (u i))) atTop (𝓝 y)) :
    y ∈ pool := by
  have H (j : ℕ) : x+(2:ℝ)^j*y ∈ phases := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop j))
    let g (n : ℕ) := N+n
    have hg : Tendsto g atTop atTop := tendsto_atTop_mono (f:=id)
      (fun i => Nat.le_add_left _ _) tendsto_id
    exact middle_move (u:=u ∘ g) (s:=s ∘ g) j
      (fun i => witness_mono (Nat.add_le_add_left (hN (g i) (Nat.le_add_right _ _)) _) (hu _))
      (hx.comp hg) (hs.comp hg) (hy.comp hg)
  have hp : x ∈ phases := by
    choose M hM hr a ha he using fun i => (hu i).2
    exact phase_limit (m:=M) (j:=a) (Eventually.of_forall fun i => ⟨hM i,hr i⟩)
      (tendsto_atTop_mono (f:=fun i => (s i:ℤ)) (fun i => by have := ha i; omega)
        (tendsto_natCast_atTop_atTop.comp hs)) (hx.congr fun i => (he i).symm)
  exact ⟨isClosed_Icc.mem_of_tendsto hy (Eventually.of_forall fun _ => tail_unit _ _),x,hp,H⟩

theorem middle_words (d : ℕ) :
    ∃ J : ℕ, ∀ s ≥ J, ∀ x ∈ witnesses (s+J),
      cell d (tail s (exp₂ x)) ∈ expand (grid pool d) := by
  by_contra! h
  choose s hs x hx he using h
  obtain ⟨t,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (fun i => (hx i).1)
  obtain ⟨y,_,ψ,hψ,hy⟩ := isCompact_Icc.tendsto_subseq
    (fun i => tail_unit (s (φ i)) (exp₂ (x (φ i))))
  let g := φ ∘ ψ
  have hg : Tendsto g atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hh : y ∈ pool :=
    middle_limit (s:=s ∘ g) (t:=g) (u:=x ∘ g) (fun i => hx _)
      (ht.comp hψ.tendsto_atTop) ((tendsto_atTop_mono hs tendsto_id).comp hg) hg hy
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hy _ (width_pos d)).exists
  rw [Real.dist_eq] at hi
  exact he _ (expand_mem (entry pool_unit hh d) hi)

end
end Knuth.Box
