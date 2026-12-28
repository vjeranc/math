import Math.Knuth.Moments
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Derandomized prediction. A tail is exceptional if at least half the
available contexts (in aggregate) lose a bit of log-count. Two ordinary
tails with the same past necessarily agree on the entire lookahead.
-/
namespace Knuth
open Finset
noncomputable section

def tail (j : ℕ) (x : ℝ) : ℝ := Int.fract ((2:ℝ)^j*x)

theorem tail_add (j s : ℕ) (x : ℝ) : tail s (tail j x) = tail (j+s) x := by
  have he : (2:ℝ)^s * tail j x = (2:ℝ)^(j+s)*x - (↑((2:ℤ)^s * cell j x) : ℝ) := by
    simp only [tail, cell, Int.fract, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  unfold tail at *
  rw [he, Int.fract_sub_intCast]

theorem cell_mono {m n : ℕ} {x y : ℝ} (h : cell n x = cell n y) (hle : m ≤ n) :
    cell m x = cell m y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hf (a : ℝ) : cell m a = cell (m+d) a / (↑(2^d : ℕ) : ℤ) := by
    unfold cell
    rw [← Int.floor_div_natCast]
    push_cast
    congr 1
    rw [pow_add]
    field_simp
  rw [hf x, hf y, h]

theorem cell_tail (s i : ℕ) (x : ℝ) :
    cell i (tail s x) = cell (s+i) x - (2:ℤ)^i * cell s x := by
  have h : (2:ℝ)^i * tail s x = (2:ℝ)^(s+i)*x - (↑((2:ℤ)^i * cell s x) : ℝ) := by
    simp only [tail, cell, Int.fract, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  unfold cell at *
  rw [h, Int.floor_sub_intCast]

def Covers (E : Set ℝ) (m : ℕ) (W : Finset ℝ) : Prop :=
  ∀ x ∈ E, ∃ y ∈ W, cell m x = cell m y

def Invariant (E : Set ℝ) : Prop := ∀ x ∈ E, ∀ j, tail j x ∈ E

def bucket (W : Finset ℝ) (x : ℝ) (i : ℕ) : Finset ℝ :=
  W.filter fun y => cell i x = cell i y

def bits (W : Finset ℝ) (x : ℝ) (i : ℕ) : ℕ :=
  Nat.log 2 (bucket W x i).card

variable {W : Finset ℝ} {E : Set ℝ} {n i r B : ℕ} {x y : ℝ}

theorem bucket_sub {j : ℕ} (h : i ≤ j) : bucket W x j ⊆ bucket W x i := by
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, cell_mono he h⟩

theorem bits_anti {j : ℕ} (h : i ≤ j) : bits W x j ≤ bits W x i :=
  Nat.log_mono_right (card_le_card (bucket_sub h))

theorem bits_le (hw : W.card ≤ 2^B) : bits W x i ≤ B := by
  unfold bits
  exact (Nat.log_mono_right ((card_filter_le _ _).trans hw)).trans_eq (Nat.log_pow (by decide) B)

private theorem loss {a b : ℕ} (ha : 0 < a) (hab : a+a ≤ b) :
    Nat.log 2 a < Nat.log 2 b := by
  have e := Nat.log_mul_base (b:=2) (by decide) ha.ne'
  rw [mul_two] at e
  exact e.symm.le.trans (Nat.log_mono_right hab)

/-- A split between two continuations halves at least one of their counts. -/
theorem split_loss (hw : Covers E (n+r) W) (hx : x ∈ E) (hy : y ∈ E)
    (hi : i ≤ n) (he : cell i x = cell i y) (hne : cell (i+r) x ≠ cell (i+r) y) :
    1 ≤ (bits W x i - bits W x (i+r)) + (bits W y i - bits W y (i+r)) := by
  have pos (z : ℝ) (hz : z ∈ E) : 0 < (bucket W z (i+r)).card := by
    obtain ⟨q,hq,eq⟩ := hw z hz
    exact card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,cell_mono eq (by omega)⟩⟩
  have dis : Disjoint (bucket W x (i+r)) (bucket W y (i+r)) := by
    exact disjoint_left.mpr fun _ h₁ h₂ =>
      hne ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
  have heq : bucket W x i = bucket W y i := by simp only [bucket, he]
  have sub : bucket W x (i+r) ∪ bucket W y (i+r) ⊆ bucket W x i := by
    apply union_subset (bucket_sub (by omega))
    rw [heq]
    exact bucket_sub (by omega)
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis] at hc
  rcases le_total (bucket W x (i+r)).card (bucket W y (i+r)).card with a|a
  · have l := loss (pos x hx) (b:=(bucket W x i).card) (by omega)
    unfold bits
    omega
  · rw [heq] at hc
    have l := loss (pos y hy) (b:=(bucket W y i).card) (by omega)
    unfold bits
    omega

def dropBits (W : Finset ℝ) (r u : ℕ) (z : ℝ) :=
  bits W z u - bits W z (u+r)

def score (W : Finset ℝ) (n r i : ℕ) (x : ℝ) :=
  ∑ u ∈ range n, dropBits W r u (tail (i-u) x)

def Bad (W : Finset ℝ) (n r i : ℕ) (x : ℝ) : Prop :=
  n ≤ 2 * score W n r i x

theorem prediction (inv : Invariant E) (hw : Covers E (n+r) W) (hi : n ≤ i)
    (hx : x ∈ E) (hy : y ∈ E) (h : cell i x = cell i y)
    (gx : ¬Bad W n r i x) (gy : ¬Bad W n r i y) : cell (i+r) x = cell (i+r) y := by
  by_contra hn
  have hxy : n ≤ score W n r i x + score W n r i y := by
    unfold score
    rw [← sum_add_distrib]
    conv_lhs => rw [show n = ∑ _u ∈ range n, (1:ℕ) by simp]
    apply sum_le_sum
    intro u hu
    have hu' := mem_range.mp hu
    apply split_loss hw (inv _ hx _) (inv _ hy _) hu'.le
    · rw [cell_tail, cell_tail, Nat.sub_add_cancel (by omega : u ≤ i), h,
        cell_mono h (Nat.sub_le i u)]
    · rw [cell_tail, cell_tail, show i-u+(u+r)=i+r by omega, cell_mono h (Nat.sub_le i u)]
      exact fun he => hn (by omega)
  unfold Bad at gx gy
  omega


theorem score_tail (W : Finset ℝ) (r j : ℕ) (hi : n ≤ i) (x : ℝ) :
    score W n r i (tail j x) = score W n r (i+j) x := by
  apply sum_congr rfl
  intro u hu
  have := mem_range.mp hu
  rw [tail_add, show j+(i-u)=i+j-u by omega]

/-- At one fixed start position, the total drop is at most r times
the initial number of bits, even for overlapping continuations. -/
theorem sum_drop (hw : W.card ≤ 2^B) (r n : ℕ) (x : ℝ) :
    ∑ u ∈ range n, dropBits W r u x ≤ r*B := by
  unfold dropBits
  rw [sum_tsub_distrib _ (fun u _ => bits_anti (by omega))]
  have h := sum_range_add (bits W x) n r
  have h' := sum_range_add (bits W x) r n
  rw [add_comm r n] at h'
  simp_rw [add_comm r] at h'
  have he : ∑ j ∈ range r, bits W x j ≤ r*B := calc
    _ ≤ ∑ _j ∈ range r, B := sum_le_sum fun _ _ => bits_le hw
    _ = _ := by simp
  omega

private theorem sum_segment (f : ℕ → ℕ) {a n : ℕ} (h : a ≤ n) (L : ℕ) :
    ∑ j ∈ range L, f (a+j) ≤ ∑ j ∈ range (n+L), f j := by
  calc
    _ ≤ ∑ j ∈ range (a+L), f j := by rw [sum_range_add]; omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

theorem score_sum (hw : W.card ≤ 2^B) (r n : ℕ) {i : ℕ} (hi : n ≤ i) (L : ℕ) (x : ℝ) :
    ∑ j ∈ range L, score W n r (i+j) x ≤ (n+L)*(r*B) := by
  unfold score
  rw [sum_comm]
  calc
    _ ≤ ∑ u ∈ range n, ∑ j ∈ range (n+L), dropBits W r u (tail (i-n+j) x) := by
      apply sum_le_sum
      intro u hu
      have := mem_range.mp hu
      have hh := sum_segment (fun j => dropBits W r u (tail (i-n+j) x))
        (a:=n-u) (Nat.sub_le n u) L
      refine le_trans (le_of_eq ?_) hh
      apply sum_congr rfl
      intro j _
      rw [show i+j-u = i-n+(n-u+j) by omega]
    _ ≤ (n+L)*(r*B) := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _j ∈ range (n+L), r*B := sum_le_sum fun _ _ => sum_drop hw _ _ _
        _ = _ := by simp

open Classical in
theorem count_bad (hw : W.card ≤ 2^B) (r n : ℕ) {i : ℕ} (hi : n ≤ i) (L : ℕ) (x : ℝ) :
    ( (range L).filter (fun j => Bad W n r (i+j) x) ).card * n ≤ 2*((n+L)*(r*B)) := by
  let s := (range L).filter (fun j => Bad W n r (i+j) x)
  calc
    _ = ∑ _j ∈ s, n := by simp [s]
    _ ≤ ∑ j ∈ s, 2 * score W n r (i+j) x := sum_le_sum fun _ hj => (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ range L, 2 * score W n r (i+j) x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (score_sum hw _ _ hi _ _)

end
end Knuth

