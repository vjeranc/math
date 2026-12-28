import Proofs.Knuth.FromFour.Digits

/-! If the projection of all admissible tails has positive growth,
we can repeatedly choose many increments that preserve that growth. -/
namespace Knuth.Box
open Finset Filter
open scoped Topology
noncomputable section
open Classical

def pool : Set ℝ := Set.Icc (0:ℝ) 1 ∩ tails
def branch (x : ℝ) : Set ℝ := Set.Icc (0:ℝ) 1 ∩ {y | Fiber x y}
def live (a x : ℝ) : Prop := x ∈ Set.Icc (0:ℝ) 1 ∧ Rich a (branch x)

variable {a x y : ℝ}

theorem pool_unit : UnitSet pool := fun _ h => h.1
theorem branch_unit (x : ℝ) : UnitSet (branch x) := fun _ h => h.1
theorem into_pool {x : ℝ} : branch x ⊆ pool := fun _ h => ⟨h.1,x,h.2⟩

theorem pool_inv : Invariant pool := fun _ h j => ⟨tail_unit _ _, shift_tails h.2 j _⟩

theorem branch_inv (x : ℝ) : Invariant (branch x) := by
  intro y hy j
  refine ⟨tail_unit _ _,hy.2.1,fun i => ?_⟩
  have H := phases_add (hy.2.2 (i+j)) (-((2:ℤ)^i*cell j y))
  rw [pow_add] at H
  push_cast at H
  convert H using 1
  unfold tail Int.fract cell
  ring

theorem pool_compact : IsCompact pool := by
  apply isCompact_Icc.inter_right
  apply isClosed_of_closure_subset
  intro y hy
  by_cases h : y ∈ tails
  · exact h
  have he : tails \ {y} = tails := Set.sdiff_singleton_eq_self h
  have hl : y ∈ limits tails := by unfold limits; simpa [he] using hy
  obtain ⟨x,_,hx⟩ := limits_fiber hl
  exact ⟨x,hx⟩

theorem branch_compact (x : ℝ) : IsCompact (branch x) := by
  apply isCompact_Icc.inter_right
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hy
  exact ⟨(hu 0).1,fun i => phases_closed.mem_of_tendsto
    ((ht.const_mul ((2:ℝ)^i)).const_add x) (Eventually.of_forall fun j => (hu j).2 i)⟩

theorem normalize_branch (h : Fiber x y) : Fiber (Int.fract x) y := by
  refine ⟨phases_fract h.1, fun j => ?_⟩
  have H := phases_add (h.2 j) (-⌊x⌋)
  rw [Int.cast_neg] at H
  convert H using 1
  unfold Int.fract
  ring

theorem first_live (ha : 1 < a) (hr : Rich a pool) : ∃ t, live a t := by
  by_contra! h
  have hh := prune ha pool_unit pool_inv pool_compact hr ∅ expand_id (by
    intro y hy _
    obtain ⟨x,hx⟩ := hy.2
    have hu := tail_unit 0 x
    simp only [tail, pow_zero,one_mul] at hu
    have hn : ¬ Rich a (branch (Int.fract x)) := fun hr' => h _ ⟨hu,hr'⟩
    unfold Rich at hn
    push Not at hn
    obtain ⟨d,hd⟩ := hn
    refine ⟨(d,0,grid (branch (Int.fract x)) d),?_,fun j _ => ?_⟩
    · change ((grid (branch (Int.fract x)) d).card:ℝ) < a^d
      linarith
    exact entry (branch_unit _) (branch_inv _ _ ⟨hy.1,normalize_branch hx⟩ j) d) 0
  norm_num [grid] at hh

/-- All sufficiently late digits of the mantissa are close to
the branch above this particular phase. -/
theorem late (hx : x ∈ phases) (d : ℕ) :
    ∃ J : ℕ, ∀ j ≥ J, cell d (tail j (exp₂ x)) ∈ expand (grid (branch x) d) := by
  by_contra! h
  choose k hk he using h
  obtain ⟨y,hy,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq
    (fun n => tail_unit (k n) (exp₂ x))
  have hk' : Tendsto (fun n => (k (φ n):ℤ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_atTop_mono hk tendsto_id).comp hφ.tendsto_atTop)
  have hf : y ∈ branch x := by
    refine ⟨hy,fiber_limit (t:=fun _ => x) (a:=fun n => cell (k (φ n)) (exp₂ x))
      (fun _ => hx) tendsto_const_nhds hk' ?_⟩
    simpa only [Int.cast_natCast, enat,Function.comp_def,cell,tail,Int.fract] using ht
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht _ (width_pos d)).exists
  rw [Real.dist_eq] at hn
  exact he _ (expand_mem (entry (branch_unit x) hf d) hn)

def next (a x : ℝ) := branch x ∩ {y | live a (Int.fract (x+y))}

theorem next_bound (ha : 1 < a) (hx : live a x) (n : ℕ) :
    a^n ≤ 16 * (grid (next a x) n).card := by
  apply prune ha (branch_unit x) (branch_inv x) (branch_compact x) hx.2 _
    (expand_exp hx.1) _ n
  intro y hy hn
  have hn' : ¬ Rich a (branch (Int.fract (x+y))) :=
    fun h => hn ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,h⟩
  unfold Rich at hn'
  push Not at hn'
  obtain ⟨d,hd⟩ := hn'
  have he : x+y ∈ phases := by simpa using hy.2.2 0
  obtain ⟨J,hJ⟩ := late he d
  let W := grid (branch (Int.fract (x+y))) d
  refine ⟨(d,J,expand W),?_,fun j hj => ?_⟩
  · change ((expand W).card:ℝ) < a^d
    have h : ((expand W).card:ℝ) ≤ W.card * (3:ℝ) := by exact_mod_cast expand_size W
    change 8 * (W.card:ℝ) < a^d at hd
    linarith
  have sub : grid (branch (x+y)) d ⊆ W := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := (mem_grid (branch_unit _)).mp hu
    exact entry (branch_unit _) ⟨hz.1,normalize_branch hz.2⟩ d
  obtain ⟨p,hp,hp'⟩ := mem_image.mp (hJ j hj)
  have hc := mem_product.mp hp
  exact mem_image.mpr ⟨p,mem_product.mpr ⟨sub hc.1,hc.2⟩,hp'⟩

end
end Knuth.Box
