import Math.Knuth.Compression
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
The abstract contradiction from Section 5. All counts are finite.
A single exponent 1/16 with eventual constant 1 suffices. No invariant
measure on the set of paths or on the possible choices is needed.
-/
namespace Knuth
open Finset
noncomputable section

def Aperiodic (E : Set ℝ) :=
  ∀ x ∈ E, ∀ q : ℕ, 0 < q → tail q x ≠ x

def Sparse {α β : Type} (S : Set α) (view : ℕ → α → β) :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ s : Finset β,
    (Nat.log 2 s.card)^16 ≤ m ∧ ∀ x ∈ S, view m x ∈ s

private theorem narrow {a : ℝ} (ha : 0 < a) : ∃ n : ℕ, width n < a := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt a⁻¹ (show (1:ℝ) < 2 by norm_num)
  exact ⟨n,(inv_lt_comm₀ (by positivity) ha).mpr hn⟩

variable {E : Set ℝ} {P : Set Point} {c : ℝ}

private theorem min_tail (closedE : IsCompact E) (ne : E.Nonempty)
    (unitE : E ⊆ Set.Ico (0:ℝ) 1) (ap : Aperiodic E) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ E, a ≤ x := by
  obtain ⟨a,ha,hm⟩ := closedE.exists_isMinOn ne (continuousOn_id : ContinuousOn id E)
  refine ⟨a,lt_of_le_of_ne (unitE ha).1 ?_,fun _ hx => hm hx⟩
  intro h
  subst a
  exact ap _ ha 1 (by decide) (by simp [tail])

theorem uniform_margin (closedE : IsCompact E) (ne : E.Nonempty)
    (unitE : E ⊆ Set.Ico (0:ℝ) 1) (ap : Aperiodic E) (inv : Invariant E) :
    ∃ d, Margin E d := by
  obtain ⟨a,ha,hm⟩ := min_tail closedE ne unitE ap
  obtain ⟨d,hd⟩ := narrow (half_pos ha)
  have aux (x y : ℝ) (hy : y ∈ E) (i : ℕ) (h : |x-y| < width (i+d)) :
      cell (i+1) x ≥ cell (i+1) y := by
    by_contra! hlt
    have hh : (↑(cell (i+1) x):ℝ)+1 ≤ ↑(cell (i+1) y) := by exact_mod_cast hlt
    have h₁ := Int.lt_floor_add_one ((2:ℝ)^(i+1)*x)
    have h₂ := hm _ (inv y hy (i+1))
    unfold cell at hh
    unfold tail Int.fract at h₂
    rw [width_add, width, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h
    have lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (neg_le_abs (x-y))
      (show 0 ≤ (2:ℝ)^i by positivity)) h
    rw [pow_succ] at hh h₁ h₂
    linarith
  refine ⟨d,fun x hx y hy i h => le_antisymm ?_ (aux x y hy i h)⟩
  exact aux y x hx i (by rwa [abs_sub_comm])

theorem uniform_separation (closedE : IsCompact E) (ne : E.Nonempty)
    (unitE : E ⊆ Set.Ico (0:ℝ) 1) (ap : Aperiodic E) (inv : Invariant E)
    (A : ℕ) : ∃ m₀, ∀ m ≥ m₀, Separated E A m := by
  obtain ⟨a,ha,hm⟩ := min_tail closedE ne unitE ap
  have hc (q : ℕ) : ContinuousOn (tail q) E := by
    intro x hx
    have hpos := ha.trans_le (hm _ (inv _ hx q))
    have hne : (2:ℝ)^q*x ≠ (↑⌊(2:ℝ)^q*x⌋ : ℝ) := by
      unfold tail Int.fract at hpos
      linarith
    have h : ContinuousAt (fun z : ℝ => (2:ℝ)^q*z) x := continuousAt_const.mul continuousAt_id
    exact ((continuousAt_fract hne).comp h).continuousWithinAt
  have H (q : ℕ) : ∃ n, ∀ m ≥ n, ∀ x ∈ E, 0 < q → width m < |tail q x - x| := by
    by_cases hq : 0 < q
    swap
    · exact ⟨0,fun _ _ _ _ hh => (hq hh).elim⟩
    obtain ⟨u,hu,hle⟩ := closedE.exists_isMinOn ne ((hc q).sub continuousOn_id).abs
    obtain ⟨n,hn⟩ := narrow (abs_pos.mpr (sub_ne_zero.mpr (ap u hu q hq)))
    exact ⟨n,fun _ h _ hx _ => ((width_anti h).trans_lt hn).trans_le (hle hx)⟩
  choose n hn using H
  refine ⟨(range A).sup n,fun m h x hx i hi j hj he => ?_⟩
  have key (u v : ℕ) (hv : v < A) (lt : u < v)
      (e : cell m (tail u x) = cell m (tail v x)) : False := by
    have hr := hn (v-u) m ((le_sup (f:=n) (mem_range.mpr (by omega : v-u < A))).trans h)
      _ (inv _ hx u) (by omega)
    rw [tail_add, Nat.add_sub_of_le lt.le] at hr
    exact hr.not_ge (close_of_cell e.symm)
  rcases lt_trichotomy i j with ht|ht|ht
  · exact (key i j hj ht he).elim
  · exact ht
  · exact (key j i hi ht he.symm).elim

private theorem precision_lt {d k : ℕ} (h : Large d k) : precision k < (size k)^16 := by
  have H : 258 ≤ depth k := (le_trans (by decide : 258 ≤ 8192) h.1).trans (size_le_depth _)
  have h₁ : precision k ≤ 257*depth k := by
    rw [precision, depth_succ]
    have := size_le_depth k
    omega
  calc
    _ ≤ _ := h₁
    _ < depth k * depth k := Nat.mul_lt_mul_of_pos_right (by omega) (depth_pos _)
    _ = _ := by unfold depth; ring

theorem Sparse.labels {α β : Type} {S : Set α} {view : ℕ → α → β}
    (h : Sparse S view) : ∃ k₀, ∀ k ≥ k₀, ∃ s : Finset β,
      s.card ≤ 2^size k ∧ ∀ x ∈ S, view (precision k) x ∈ s := by
  obtain ⟨m₀,hm₀⟩ := h
  obtain ⟨l,hl⟩ := exists_large 0
  refine ⟨max l m₀,fun k hk => ?_⟩
  have hle : m₀ ≤ precision k := by
    have hj : k < size k := Nat.lt_two_pow_self
    unfold precision
    omega
  obtain ⟨s,hs,hh⟩ := hm₀ _ hle
  have hlt : Nat.log 2 s.card < size k := (Nat.pow_lt_pow_iff_left (by decide : 16 ≠ 0)).mp
    (hs.trans_lt (precision_lt (hl.mono (by omega))))
  exact ⟨s,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.card).le.trans
    (Nat.pow_le_pow_right (by decide) hlt),hh⟩

theorem dictionaries (h : Sparse E cell) :
    ∃ W : Dictionaries, ∃ l, ∀ k ≥ l, light W k ∧ Covers E (depth k + size k) (W k) := by
  classical
  obtain ⟨l,hl⟩ := h.labels
  have ht (k : ℕ) : ∃ s : Finset ℝ, l ≤ k → s.card ≤ 2^size k ∧
      Covers E (depth k + size k) s := by
    by_cases hk : l ≤ k
    swap
    · exact ⟨∅,fun he => (hk he).elim⟩
    obtain ⟨s,hs,hc⟩ := hl k hk
    let g (z : ℤ) := (z:ℝ) / 2^precision k
    have hg (z : ℤ) : cell (precision k) (g z) = z := by
      unfold cell g
      rw [mul_div_cancel₀ _ (by positivity), Int.floor_intCast]
    refine ⟨s.image g, fun _ => ⟨card_image_le.trans hs,fun x hx =>
      ⟨_,mem_image_of_mem g (hc x hx),?_⟩⟩⟩
    exact cell_mono (hg _).symm (Nat.add_le_add_right (depth_mono (Nat.le_succ k)) _)
  choose W hW using ht
  exact ⟨W,l,fun k hk => hW k hk⟩

/-- Abstract form of the contradiction. A sparse set of phase/scale
states cannot support all forward shifts of a fresh aperiodic tail
at each of its points. -/
theorem no_sparse_walk (start : P.Nonempty) (av : Available P E c)
    (closedE : IsCompact E) (unitE : E ⊆ Set.Ico (0:ℝ) 1)
    (ap : Aperiodic E) (inv : Invariant E)
    (incSparse : Sparse E cell) (stateSparse : Sparse P label) : False := by
  obtain ⟨p,hp⟩ := start
  obtain ⟨x,hx,_⟩ := av _ hp
  obtain ⟨d,margin⟩ := uniform_margin closedE ⟨x,hx⟩ unitE ap inv
  obtain ⟨l₁,hl₁⟩ := exists_large d
  obtain ⟨W,l₂,hl₂⟩ := dictionaries incSparse
  obtain ⟨l₃,hl₃⟩ := stateSparse.labels
  let l := l₁ + l₂ + l₃
  have hl : Large d l := hl₁.mono (by unfold l; omega)
  obtain ⟨m,hm⟩ := uniform_separation closedE ⟨x,hx⟩ unitE ap inv (2*2^(size l + 5))
  let K := l+m+1
  have he : m ≤ depth K := by
    have hj : K < size K := Nat.lt_two_pow_self
    have hd := size_le_depth K
    unfold K at *
    omega
  refine finite_contradiction (W:=W) margin inv ⟨p,hp⟩ av hl (show l < K by unfold K; omega)
    (fun k hk _ => (hl₂ k (by unfold l at hk; omega)).1)
    (fun k hk _ => (hl₂ k (by unfold l at hk; omega)).2) ?_ (hm _ he)
  intro k hk _
  obtain ⟨s,hs,hcov⟩ := hl₃ k (by unfold l at hk; omega)
  exact coding_of_cover s hs hcov

end
end Knuth

