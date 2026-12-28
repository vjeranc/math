import Math.Knuth.Grid
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum

/-! A variable-length covering bound. Near records replace a measure of
maximal entropy and also handle the loss at ambiguous binary endpoints. -/
namespace Knuth.Box
open Finset Filter
noncomputable section
open Classical

private theorem recent (f : ℕ → ℝ) (hf : ∀ i, 1 ≤ 8*f i) (L : ℕ) :
    ∃ n ≥ L, ∀ d ≤ L, f (n-d) ≤ 2*f n := by
  by_contra! h
  obtain ⟨i,_,hi⟩ := (range (L+1)).exists_max_image f (by simp)
  have bd (n : ℕ) : f n ≤ f i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ L
      · exact hi n (mem_range.mpr (by omega))
      obtain ⟨d,hd,he⟩ := h n (by omega)
      have hd' : d ≠ 0 := by
        intro h0
        rw [h0,Nat.sub_zero] at he
        linarith [hf n]
      linarith [ih (n-d) (by omega),hf n]
  have drop (k n : ℕ) (hn : k*L ≤ n) : (2:ℝ)^k * f n ≤ f i := by
    induction k generalizing n with
    | zero => simpa using bd n
    | succ k ih =>
      rw [Nat.succ_mul] at hn
      obtain ⟨d,hd,he⟩ := h n (by omega)
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left he.le (by positivity)).trans (ih _ (by omega))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (8*f i) (by norm_num : (1:ℝ)<2)
  nlinarith [mul_le_mul_of_nonneg_left (hf (k*L)) (show (0:ℝ) ≤ 2^k by positivity),
    drop k (k*L) le_rfl]

variable {S : Set ℝ} {a : ℝ}

theorem near_record (ha : 1 < a) (hr : Rich a S) (L : ℕ) :
    ∃ n ≥ L, ∀ d ≤ L, (grid S (n-d)).card * a^d ≤ 2 * (grid S n).card := by
  have hp := zero_lt_one.trans ha
  obtain ⟨n,hn,hh⟩ := recent (fun i => (grid S i).card / a^i)
    (fun i => by rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]; exact hr i) L
  refine ⟨n,hn,fun d hd => ?_⟩
  have H := hh d hd
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    show a^n = a^d * a^(n-d) by rw [← pow_add,Nat.add_sub_of_le (hd.trans hn)],
    ← mul_assoc] at H
  exact le_of_mul_le_mul_right H (by positivity)

private theorem cover_cost (ha : 1 < a) (hs : UnitSet S) (hi : Invariant S) (hr : Rich a S)
    (D : ℕ → ℕ) (W : ℕ → Finset ℤ) (t : Finset ℕ)
    (hc : ∀ x ∈ S, ∃ i ∈ t, cell (D i) x ∈ W i) :
    (1:ℝ) ≤ 2 * ∑ i ∈ t, (W i).card / a^(D i) := by
  have hp := zero_lt_one.trans ha
  let L := t.sup D
  obtain ⟨n,hn,hN⟩ := near_record ha hr L
  have hd (i : ℕ) (h : i ∈ t) : D i ≤ L := le_sup h
  have sub : grid S n ⊆ t.biUnion (fun i => joinWords (W i) (grid S (n-D i)) (n-D i)) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := (mem_grid hs).mp hk
    obtain ⟨i,hi',he⟩ := hc x hx
    refine mem_biUnion.mpr ⟨i,hi',?_⟩
    have H := join_mem he (entry hs (hi _ hx (D i)) (n-D i))
    rwa [Nat.add_sub_of_le ((hd i hi').trans hn)] at H
  have hc' := (card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum (fun i _ => join_size _ _ _)))
  have hp' : (0:ℝ) < (grid S n).card := by
    linarith [hr n,show 0 < a^n by positivity]
  apply le_of_mul_le_mul_right _ hp'
  rw [one_mul,mul_assoc, sum_mul, mul_sum]
  refine (Nat.cast_le.mpr hc').trans ?_
  push_cast
  apply sum_le_sum
  intro i hi'
  rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (hN _ (hd i hi')) (Nat.cast_nonneg (α:=ℝ) (W i).card)
  linarith

/-- Countably many exceptional sets, each coverable at arbitrarily
small normalized cost, cannot remove most of the words at any depth. -/
theorem remove_small (ha : 1 < a) (hs : UnitSet S) (hi : Invariant S)
    (hk : IsCompact S) (hr : Rich a S) (A : Set ℝ) (B : ℕ → Set ℝ)
    (cover : ∀ x ∈ S, x ∈ A ∨ ∃ i, x ∈ B i)
    (cheap : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, (grid (S ∩ B i) d).card / a^d ≤ ε) :
    ∀ n : ℕ, a^n ≤ 16 * (grid (S ∩ A) n).card := by
  intro n
  have hp := zero_lt_one.trans ha
  choose d hd using fun i => cheap i ((1/2)^i/32) (by positivity)
  let U : ℕ → Set ℝ := fun i => Nat.casesOn i (S ∩ A) (fun j => S ∩ B j)
  let D : ℕ → ℕ := fun i => Nat.casesOn i n d
  let O := fun i => padded (U i) (D i)
  have hu (i : ℕ) : UnitSet (U i) := by
    cases i <;> exact fun _ h => hs h.1
  have hcov : S ⊆ ⋃ i, O i := by
    intro x hx
    rcases cover _ hx with h|⟨j,h⟩
    · exact Set.mem_iUnion.mpr ⟨0,mem_padding (S:=U 0) ⟨hx,h⟩ _⟩
    exact Set.mem_iUnion.mpr ⟨j+1,mem_padding (S:=U (j+1)) ⟨hx,h⟩ _⟩
  obtain ⟨s,hsub⟩ := hk.elim_finite_subcover O (fun _ => padding_open _ _) hcov
  obtain ⟨l,hl⟩ := s.exists_nat_subset_range
  have H := cover_cost ha hs hi hr D (fun i => expand (grid (U i) (D i))) (range (l+1)) (by
    intro x hx
    obtain ⟨i,hi',hh⟩ := Set.mem_iUnion₂.mp (hsub hx)
    exact ⟨i,range_mono (Nat.le_succ _) (hl hi'),padding_word (hu i) hh⟩)
  have cost (i : ℕ) : ((expand (grid (U i) (D i))).card:ℝ) / a^(D i) ≤
      3 * ((grid (U i) (D i)).card / a^(D i)) := by
    rw [← mul_div_assoc, mul_comm 3]
    exact div_le_div_of_nonneg_right (by exact_mod_cast expand_size _) (by positivity)
  have HH := H.trans (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range (l+1))
    (fun i _ => cost i)) (by norm_num))
  rw [← mul_sum, sum_range_succ'] at HH
  have hsum : ∑ i ∈ range l, ((grid (U (i+1)) (D (i+1))).card:ℝ) / a^(D (i+1)) ≤ 1/16 := by
    refine (sum_le_sum (s:=range l) (fun i _ => hd i)).trans ?_
    rw [← sum_div, geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    rw [show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num, div_neg,div_div_eq_mul_div]
    linarith [show (0:ℝ) ≤ (1/2)^l by positivity]
  change 1 ≤ 2 * (3 * (_ + (grid (S ∩ A) n).card / a^n)) at HH
  have aux : 1/16 ≤ ((grid (S ∩ A) n).card:ℝ) / a^n := by linarith
  rw [le_div_iff₀ (by positivity)] at aux
  linarith

end
end Knuth.Box
