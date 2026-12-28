import Proofs.Knuth.FromFour.Weights

namespace Knuth.Box
open Finset
noncomputable section
open Classical

variable {m j r J n : ℕ} {D x M e : ℝ} {U : Family r}

def fraction (U : Family r) (j n : ℕ) (i : Fin r) (k : ℤ) : ℝ :=
  (grid (slice (U i) j k) n).card / (grid (U i) n).card

theorem fraction_prob (hs : ∀ i, UnitSet (U i)) (hj : j ≤ n) :
    Prob (fun i => grid (U i) j) (fraction U j n) := by
  refine ⟨fun _ _ => by unfold fraction; positivity,fun i => ?_⟩
  unfold fraction
  rw [← sum_div,← Nat.cast_sum]
  by_cases h : (grid (U i) n).card = 0
  · simp [h]
  exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (partition_mass (hs i) hj))

theorem joint_fraction (U : Family r) (v : Word r) (j n : ℕ) :
    joint (fraction U j n) v = (rect (cut U j v) n).card / ((rect U n).card:ℝ) := by
  simp only [joint, fraction,prod_div_distrib,rect_card,Nat.cast_prod,cut]

theorem row_count (hs : ∀ i, UnitSet (U i)) (hc : ∀ i, Cluster (U i) j) (m : ℕ) (x : ℝ) :
    ((routes x U (j+m)).card:ℝ) ≤ ((2:ℝ)^m)^r := by
  refine (Nat.cast_le.mpr (card_filter_le (rect U (j+m)) (admits x (j+m)))).trans ?_
  rw [rect_card,Nat.cast_prod]
  have h := prod_le_prod₀ (s:=univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (grid (U i) (j+m)).card)
    (fun i _ => (show ((grid (U i) (j+m)).card:ℝ) ≤ 2^m by
      exact_mod_cast cluster_count (hs i) (hc i) m))
  simpa using h

/-- Iterate the strict loss, measuring each child by the number of
available completions in each coordinate separately. -/
theorem local_upper (holes' : Holes J D) (hd : 1 ≤ D) (hr : r = 2^m)
    (he : 0 < e) (he' : e < 1/2) (hm : (D+1)^r + 1 ≤ M)
    (budget : Budget r ((2^m)^r) M e) (x : ℝ) (hj : J ≤ j)
    (hs : ∀ i, UnitSet (U i)) (hc : ∀ i, Cluster (U i) j) (k : ℕ)
    (hn : n = j+m*k) :
    ((routes x U n).card:ℝ) ≤ ((rect U n).card:ℝ)^(1-e) * (M^(2*e))^k := by
  have hp : 0 < M := by linarith [show 0 ≤ (D+1)^r from pow_nonneg (by linarith) r]
  induction k generalizing j U with
  | zero =>
    simp only [Nat.mul_zero,add_zero] at hn
    subst n
    have h : (rect U j).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      ext i
      obtain ⟨u,hu,hu'⟩ := (mem_grid (hs i)).mp (Fintype.mem_piFinset.mp ha i)
      obtain ⟨v,hv,hv'⟩ := (mem_grid (hs i)).mp (Fintype.mem_piFinset.mp hb i)
      exact hu'.symm.trans ((hc i _ hu _ hv).trans hv')
    refine (Nat.cast_le.mpr (card_filter_le (rect U j) (admits x j))).trans ?_
    rcases (show (rect U j).card = 0 ∨ (rect U j).card = 1 by omega) with hh|hh
    · rw [hh,Nat.cast_zero]; positivity
    simp [hh]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (m*k) m, ← add_assoc] at hn
    have hjn : j+m ≤ n := by omega
    by_cases hR : (rect U n).card = 0
    · have h : (routes x U n).card = 0 := Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans hR.le)
      rw [h,Nat.cast_zero]
      positivity
    let B := routes x U (j+m)
    have hweight := budget (fun i => grid (U i) (j+m)) (fraction U (j+m) n)
      B (fraction_prob hs hjn) (filter_subset _ _) (row_count hs hc _ x)
      (fun A hA => (add_le_add_left (rectangle_bound holes' hd hj hr hs hc A hA) 1).trans hm)
    have bound : ∑ v ∈ B, ((rect (cut U (j+m) v) n).card:ℝ)^(1-e) ≤
        ((rect U n).card:ℝ)^(1-e) * M^(2*e) := by
      have de (b c : ℕ) : ((b:ℝ) / c) ^ (1-e) = (b:ℝ)^(1-e) / (c:ℝ)^(1-e) :=
        Real.div_rpow (by positivity) (by positivity) _
      simp only [joint_fraction,de,← sum_div] at hweight
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp hweight
    have sub := Nat.cast_le (α:=ℝ) |>.mpr (routes_sub hs hjn x)
    rw [Nat.cast_sum] at sub
    apply sub.trans
    have H (v : Word r) := ih (j:=j+m) (U:=cut U (j+m) v) (by omega)
      (fun i => unit_slice (hs i) _ _) (fun i => cluster_slice _ _ _) hn
    refine (sum_le_sum (s:=B) (fun v _ => H v)).trans ?_
    rw [← sum_mul, pow_succ' (M^(2*e)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right bound (by positivity)

theorem grid_sub {S T : Set ℝ} (hs : UnitSet S) (ht : UnitSet T) (h : S ⊆ T) (n : ℕ) :
    grid S n ⊆ grid T n := by
  intro k hk
  obtain ⟨x,hx,rfl⟩ := (mem_grid hs).mp hk
  exact entry ht (h hx) _

/-- Before the uniform holes start, record one initial prefix per coordinate. -/
theorem upper (holes' : Holes J D) (hd : 1 ≤ D) (hr : r = 2^m)
    (he : 0 < e) (he' : e < 1/2) (hm : (D+1)^r + 1 ≤ M)
    (budget : Budget r ((2^m)^r) M e) (x : ℝ) (k : ℕ) (hn : n = J+m*k) :
    ((routes x (fun _ : Fin r => pool) n).card:ℝ) ≤
    ((grid pool J).card:ℝ)^r * ((((grid pool n).card:ℝ)^r)^(1-e) * (M^(2*e))^k) := by
  let V : Family r := fun _ => pool
  have hV : ∀ i, UnitSet (V i) := fun _ => pool_unit
  have hcard (i : ℕ) : ((rect V i).card:ℝ) = ((grid pool i).card:ℝ)^r := by
    simp [rect_card,V]
  have hb (v : Word r) : ((routes x (cut V J v) n).card:ℝ) ≤
      (((grid pool n).card:ℝ)^r)^(1-e) * (M^(2*e))^k := by
    have hp : 0 < M := by linarith [show 0 ≤ (D+1)^r from pow_nonneg (by linarith) r]
    apply (local_upper holes' hd hr he he' hm budget x le_rfl
      (fun i => unit_slice (hV i) _ _) (fun i => cluster_slice _ _ _) k hn).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    rw [← hcard]
    refine Nat.cast_le.mpr (card_le_card ?_)
    exact fun w hw => Fintype.mem_piFinset.mpr fun i =>
      grid_sub (unit_slice (hV i) _ _) (hV i) Set.inter_subset_left n
        (Fintype.mem_piFinset.mp hw i)
  have sub := Nat.cast_le (α:=ℝ) |>.mpr (routes_sub hV (show J ≤ n by omega) x)
  rw [Nat.cast_sum] at sub
  apply sub.trans
  refine (sum_le_sum (fun v _ => hb v)).trans ?_
  rw [sum_const,nsmul_eq_mul,← hcard J]
  have hp : 0 < M := by linarith [show 0 ≤ (D+1)^r from pow_nonneg (by linarith) r]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

end
end Knuth.Box
