import Proofs.Knuth.FromFour.Holes
import Mathlib.Analysis.MeanInequalities

/-! Any full Cartesian product of allowed children has bounded
geometric mean cardinality, independently of the block length. -/
namespace Knuth.Box
open Finset
noncomputable section
open Classical

variable {m j r J : ℕ} {D x : ℝ} {S : Set ℝ} {U : Family r}

def Cluster (S : Set ℝ) (j : ℕ) := ∀ u ∈ S, ∀ v ∈ S, cell j u = cell j v

theorem cluster_slice (S : Set ℝ) (j : ℕ) (k : ℤ) : Cluster (slice S j k) j :=
  fun _ hu _ hv => hu.2.trans hv.2.symm

private theorem residue (m : ℕ) (x : ℝ) : cell m (tail j x) ∈ Ico (0:ℤ) (2^m) := by
  have hh : tail j x < 1 := Int.fract_lt_one _
  refine mem_Ico.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity)
    (tail_unit j x).1),Int.floor_lt.mpr ?_⟩
  push_cast
  exact mul_lt_of_lt_one_right (by positivity) hh

theorem cluster_gap (hs : UnitSet S) (hc : Cluster S j) {u v : ℤ}
    (hu : u ∈ grid S (j+m)) (hv : v ∈ grid S (j+m)) : v-u < (2:ℤ)^m := by
  obtain ⟨a,ha,rfl⟩ := (mem_grid hs).mp hu
  obtain ⟨b,hb,rfl⟩ := (mem_grid hs).mp hv
  have h₁ := (mem_Ico.mp (residue (j:=j) m a)).1
  have h₂ := (mem_Ico.mp (residue (j:=j) m b)).2
  rw [cell_tail,hc a ha b hb] at h₁
  rw [cell_tail] at h₂
  omega

theorem cluster_count (hs : UnitSet S) (hc : Cluster S j) (m : ℕ) :
    (grid S (j+m)).card ≤ 2^m := by
  by_cases hn : (grid S (j+m)).Nonempty
  · let k := (grid S (j+m)).min' hn
    have hh : grid S (j+m) ⊆ Ico k (k+2^m) :=
      fun l hl => mem_Ico.mpr ⟨min'_le _ _ hl,by
        have h : l-k < (2:ℤ)^m := cluster_gap hs hc (min'_mem _ hn) hl
        omega⟩
    refine (card_le_card hh).trans ?_
    rw [Int.card_Ico,Int.toNat_le]
    push_cast
    omega
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem width_split (j m : ℕ) : (2:ℝ)^m * width (j+m) = width j := by
  rw [width,width,pow_add]
  field_simp

private theorem switch (r : ℕ) (f : Fin r → ℝ) (e : ℝ) (he : 0 ≤ e)
    (hf : ∀ i, f i ≤ e) (s : Finset (Fin r)) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ ∑ i ∈ s, f i) :
    ∃ b : Finset (Fin r), (∑ i ∈ b, f i) ≤ t ∧ t ≤ (∑ i ∈ b, f i)+e := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simpa,by simpa using ht'.trans (le_add_of_nonneg_right he)⟩
  | @insert a s ha ih =>
    by_cases h : t ≤ ∑ i ∈ s, f i
    · exact ih h
    rw [sum_insert ha] at ht'
    exact ⟨s,le_of_not_ge h,by linarith [hf a]⟩

private theorem amplitude (n : ℕ) (y : ℝ) :
    0 ≤ y - cell n y * width n ∧ y - cell n y * width n ≤ width n := by
  have hi : (2:ℝ)^n * width n = 1 := mul_inv_cancel₀ (by positivity)
  have he : (2:ℝ)^n*y*width n = y := by rw [mul_right_comm,hi,one_mul]
  have hw := width_pos n
  unfold cell
  constructor <;> linarith [mul_le_mul_of_nonneg_right (Int.floor_le ((2:ℝ)^n*y)) hw.le,
    mul_le_mul_of_nonneg_right (Int.lt_floor_add_one ((2:ℝ)^n*y)).le hw.le]

private theorem proxy (hr : r = 2^m) (v : Word r) (h : admits x (j+m) v) :
    ∃ p ∈ phases, x + (∑ i, (v i:ℝ)*width (j+m)) ≤ p ∧
      p ≤ x + (∑ i, (v i:ℝ)*width (j+m)) + width j := by
  obtain ⟨y,hy,hp⟩ := h
  have H (i : Fin r) : 0 ≤ y i - v i * width (j+m) ∧ y i - v i * width (j+m) ≤ width (j+m) :=
    by rw [← hy i]; exact amplitude _ _
  have h₁ := sum_nonneg (s:=univ) (fun i _ => (H i).1)
  have h₂ := sum_le_sum (s:=univ) (fun i _ => (H i).2)
  rw [sum_sub_distrib] at h₁ h₂
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  have hh : (r:ℝ)*width (j+m) = width j := by rw [hr]; push_cast; exact width_split _ _
  rw [hh] at h₂
  exact ⟨_,hp,by linarith,by linarith⟩

private theorem span_bound (holes' : Holes J D) (hj : J ≤ j) (hr : r = 2^m)
    (l u : Word r) (gap : ∀ i, u i - l i < (2:ℤ)^m)
    (allow : ∀ v : Word r, (∀ i, v i = l i ∨ v i = u i) → admits x (j+m) v) :
    (∑ i, ((u i:ℝ) - l i)) < D*r := by
  let f (i : Fin r) := ((u i:ℝ) - l i) * width (j+m)
  let t := x + ∑ i, (l i:ℝ)*width (j+m)
  have hw := width_pos (j+m)
  have hd : (r:ℝ)*width (j+m) = width j := by rw [hr]; push_cast; exact width_split _ _
  have hf (i : Fin r) : f i ≤ width j := by
    rw [← hd]
    apply mul_le_mul_of_nonneg_right _ hw.le
    have he : u i - l i < (r:ℤ) := by rw [hr]; push_cast; exact gap i
    exact_mod_cast he.le
  by_contra! h
  obtain ⟨z,hz,hgap⟩ := holes' j hj t
  have ht : z-t ≤ ∑ i, f i := by
    unfold f
    rw [← sum_mul]
    have H := mul_le_mul_of_nonneg_right h hw.le
    rw [mul_assoc,hd] at H
    linarith [hz.2]
  obtain ⟨b,hb,hb'⟩ := switch r f (width j) (width_pos j).le hf univ _ (sub_nonneg.mpr hz.1) ht
  let v : Word r := fun i => if i ∈ b then u i else l i
  have h₁ : ∀ i, v i = l i ∨ v i = u i := by
    intro i
    unfold v
    split <;> simp
  obtain ⟨p,hp,hp₁,hp₂⟩ := proxy hr v (allow v h₁)
  have eq : x + (∑ i, (v i:ℝ)*width (j+m)) = t + ∑ i ∈ b, f i := by
    have e (i : Fin r) : (v i:ℝ)*width (j+m) =
        (l i:ℝ)*width (j+m) + (if i ∈ b then f i else 0) := by
      by_cases hi : i ∈ b <;> simp [v,hi,f]
      ring
    simp_rw [e]
    rw [sum_add_distrib,sum_ite_mem,univ_inter,← add_assoc]
  rw [eq] at hp₁ hp₂
  rcases le_abs.mp (hgap p hp).le with H|H <;> linarith [width_pos j]

private theorem avg_prod {A : Fin r → Finset ℤ} (hr : 0 < r)
    (h : (∑ i, ((A i).card:ℝ)) ≤ D*r) :
    ((Fintype.piFinset A).card:ℝ) ≤ D^r := by
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have H := Real.geom_mean_le_arith_mean univ (fun _ : Fin r => (1:ℝ))
    (fun i => ((A i).card:ℝ)) (by simp) (by simpa) (fun _ _ => by positivity)
  simp only [Real.rpow_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at H
  have hh := H.trans ((div_le_iff₀ hp).mpr h)
  have hh' := pow_le_pow_left₀ (by positivity) hh r
  rw [Real.rpow_inv_natCast_pow (by positivity) hr.ne'] at hh'
  rw [Fintype.card_piFinset,Nat.cast_prod]
  exact hh'

theorem rectangle_bound (holes' : Holes J D) (hd : 1 ≤ D) (hj : J ≤ j) (hr : r = 2^m)
    (hs : ∀ i, UnitSet (U i)) (hc : ∀ i, Cluster (U i) j)
    (A : Fin r → Finset ℤ) (ha : Fintype.piFinset A ⊆ routes x U (j+m)) :
    ((Fintype.piFinset A).card:ℝ) ≤ (D+1)^r := by
  by_cases hn : (Fintype.piFinset A).Nonempty
  · obtain ⟨w,hw⟩ := hn
    have he (i : Fin r) : (A i).Nonempty := ⟨_,Fintype.mem_piFinset.mp hw i⟩
    let l : Word r := fun i => (A i).min' (he i)
    let u : Word r := fun i => (A i).max' (he i)
    have hl (i : Fin r) : l i ∈ A i := min'_mem _ _
    have hu (i : Fin r) : u i ∈ A i := max'_mem _ _
    have gap (i : Fin r) : u i - l i < (2:ℤ)^m :=
      cluster_gap (hs i) (hc i) ((mem_route.mp (ha (Fintype.mem_piFinset.mpr hl))).1 i)
        ((mem_route.mp (ha (Fintype.mem_piFinset.mpr hu))).1 i)
    have H := span_bound (x:=x) holes' hj hr l u gap (fun v hv =>
      (mem_route.mp (ha (Fintype.mem_piFinset.mpr (fun i =>
        (hv i).elim (fun h => h.symm ▸ hl i) (fun h => h.symm ▸ hu i))))).2)
    apply avg_prod (by rw [hr]; positivity)
    have hcard (i : Fin r) : ((A i).card:ℝ) ≤ (u i:ℝ)-l i+1 := by
      have hh : A i ⊆ Icc (l i) (u i) :=
        fun k hk => mem_Icc.mpr ⟨min'_le _ k hk,le_max' _ k hk⟩
      have hn := card_le_card hh
      rw [Int.card_Icc] at hn
      have hh' : l i ≤ u i := min'_le (A i) _ (hu i)
      have : ((A i).card:ℤ) ≤ u i - l i + 1 := by omega
      exact_mod_cast this
    refine (sum_le_sum (fun i _ => hcard i)).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  exact pow_nonneg (by linarith) _

end
end Knuth.Box
