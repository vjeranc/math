import Math.Knuth.Dynamics
import Mathlib.Data.Int.Interval

/-! Dyadic counting for arbitrary invariant subsets of the unit interval. -/
namespace Knuth.Box
open Finset Filter
open scoped Topology
noncomputable section
open Classical

def grid (S : Set ℝ) (n : ℕ) :=
  (Icc (0:ℤ) (2^n)).filter (fun k => ∃ x ∈ S, cell n x = k)

def UnitSet (S : Set ℝ) := S ⊆ Set.Icc (0:ℝ) 1

variable {S : Set ℝ} {a x : ℝ} {n j d : ℕ} {u : ℤ}

theorem mem_grid (hs : UnitSet S) : u ∈ grid S n ↔ ∃ x ∈ S, cell n x = u := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨x,hx,rfl⟩ := h
  have hh := hs hx
  refine mem_Icc.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) hh.1),?_⟩
  unfold cell
  conv_rhs => rw [← Int.floor_intCast (R:=ℝ) ((2:ℤ)^n)]
  apply Int.floor_mono
  push_cast
  exact mul_le_of_le_one_right (by positivity) hh.2

theorem entry (hs : UnitSet S) (hx : x ∈ S) (n : ℕ) : cell n x ∈ grid S n :=
  (mem_grid hs).2 ⟨x,hx,rfl⟩

theorem tail_unit (s : ℕ) (x : ℝ) : tail s x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem grid_bound (S : Set ℝ) (n : ℕ) : (grid S n).card ≤ 2^n+1 := by
  have h := card_filter_le (Icc (0:ℤ) (2^n)) (fun k => ∃ x ∈ S, cell n x = k)
  rw [Int.card_Icc] at h
  refine h.trans ?_
  rw [Int.toNat_le]
  push_cast
  omega

/-- Concatenation of digits, with the integer part in the first block. -/
def joinWords (A B : Finset ℤ) (d : ℕ) : Finset ℤ :=
  (A ×ˢ B).image (fun p => p.2 + 2^d * p.1)

theorem join_size (A B : Finset ℤ) (d : ℕ) :
    (joinWords A B d).card ≤ A.card * B.card := card_image_le.trans_eq (card_product A B)

theorem join_mem {A B : Finset ℤ} (ha : cell j x ∈ A) (hb : cell d (tail j x) ∈ B) :
    cell (j+d) x ∈ joinWords A B d := by
  exact mem_image.mpr ⟨(cell j x,cell d (tail j x)),mem_product.mpr ⟨ha,hb⟩,by simp [cell_tail]⟩

theorem grid_mul (hs : UnitSet S) (hi : Invariant S) (j d : ℕ) :
    (grid S (j+d)).card ≤ (grid S j).card * (grid S d).card := by
  refine (card_le_card ?_).trans (join_size _ _ d)
  intro k hk
  obtain ⟨x,hx,rfl⟩ := (mem_grid hs).1 hk
  exact join_mem (entry hs hx _) (entry hs (hi _ hx _) _)

theorem grid_pow (hs : UnitSet S) (hi : Invariant S) (d : ℕ) (k : ℕ) (hk : 0 < k) :
    (grid S (d*k)).card ≤ (grid S d).card ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (grid_mul hs hi _ _).trans (Nat.mul_le_mul_right _ ih)

def Rich (a : ℝ) (S : Set ℝ) : Prop :=
  ∀ d : ℕ, a^d ≤ 8 * (grid S d).card

theorem rich_ne (h : Rich a S) (hs : UnitSet S) : S.Nonempty := by
  have h0 := h 0
  rw [pow_zero] at h0
  have hp : (0:ℝ) < (grid S 0).card := by linarith
  obtain ⟨k,hk⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨x,hx,_⟩ := (mem_grid hs).1 hk
  exact ⟨x,hx⟩

def expand (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ (Icc (-1:ℤ) 1)).image (fun p => p.1+p.2)

theorem expand_size (A : Finset ℤ) : (expand A).card ≤ A.card * 3 :=
  card_image_le.trans (by rw [card_product]; exact le_rfl)

theorem expand_mem {A : Finset ℤ} {y : ℝ} (h : cell n y ∈ A)
    (hd : |x-y| < width n) : cell n x ∈ expand A := by
  rw [width, ← one_div,lt_div_iff₀ (by positivity),mul_comm, ← abs_of_pos
    (by positivity : 0 < (2:ℝ)^n), ← abs_mul,abs_lt,mul_sub] at hd
  have h₁ : (↑(cell n x):ℝ) < cell n y + (2:ℝ) := by
    unfold cell
    linarith [Int.floor_le ((2:ℝ)^n*x),Int.lt_floor_add_one ((2:ℝ)^n*y)]
  have h₂ : (↑(cell n y):ℝ) < cell n x + (2:ℝ) := by
    unfold cell
    linarith [Int.floor_le ((2:ℝ)^n*y),Int.lt_floor_add_one ((2:ℝ)^n*x)]
  have e : cell n x < cell n y + 2 := by exact_mod_cast h₁
  have e' : cell n y < cell n x + 2 := by exact_mod_cast h₂
  exact mem_image.mpr ⟨(cell n y,cell n x-cell n y),
    mem_product.mpr ⟨h,mem_Icc.mpr (by omega)⟩,by simp⟩

def padded (S : Set ℝ) (n : ℕ) := ⋃ y ∈ S, Metric.ball y (width n)

theorem padding_open (S : Set ℝ) (n : ℕ) : IsOpen (padded S n) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem mem_padding (h : x ∈ S) (n : ℕ) : x ∈ padded S n :=
  Set.mem_iUnion₂.mpr ⟨x,h,Metric.mem_ball_self (width_pos _)⟩

theorem padding_word (hs : UnitSet S) (h : x ∈ padded S n) :
    cell n x ∈ expand (grid S n) := by
  obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp h
  exact expand_mem (entry hs hy _) (by rw [← Real.dist_eq]; exact hd)

end
end Knuth.Box
