import Math.Knuth.Prediction

/-! Scale parameters with integral exponents. At scale k choose B = 2^k,
time blocks of B² moves and prefix depths from B⁸ to (2B)⁸. -/
namespace Knuth
open Finset
noncomputable section

def size (k : ℕ) := 2^k
def block (k : ℕ) := (size k)^2
def depth (k : ℕ) := (size k)^8
def precision (k : ℕ) := depth (k+1) + size k

theorem size_succ (k : ℕ) : size (k+1) = 2*size k := by simp [size, pow_succ']
theorem depth_succ (k : ℕ) : depth (k+1) = 256*depth k := by
  rw [depth, size_succ, mul_pow, depth]
  norm_num

theorem size_pos (k : ℕ) : 0 < size k := by unfold size; positivity
theorem block_pos (k : ℕ) : 0 < block k := by unfold block size; positivity
theorem depth_pos (k : ℕ) : 0 < depth k := by unfold depth size; positivity

theorem size_mono {k l : ℕ} (h : k ≤ l) : size k ≤ size l := Nat.pow_le_pow_right (by decide) h
theorem depth_mono {k l : ℕ} (h : k ≤ l) : depth k ≤ depth l :=
  Nat.pow_le_pow_left (size_mono h) 8
theorem size_le_depth (k : ℕ) : size k ≤ depth k := by
  simpa only [pow_one, depth] using Nat.pow_le_pow_right (size_pos k) (by decide : 1 ≤ 8)

def Large (d k : ℕ) := 8192 ≤ size k ∧ 4*k+4+d ≤ size k

theorem Large.mono {d l k : ℕ} (h : Large d l) (hl : l ≤ k) : Large d k := by
  induction k, hl using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    unfold Large at *
    rw [size_succ]
    omega

theorem exists_large (d : ℕ) : ∃ k, Large d k := by
  have H (k : ℕ) (hk : 13 ≤ k) : 5*k+4 ≤ size k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [size_succ]; omega
  exact ⟨13+d, (show 8192 ≤ size 13 by decide).trans (size_mono (by omega)),
    le_trans (by omega) (H (13+d) (by omega))⟩

theorem width_add (i j : ℕ) : width (i+j) = width i * width j := by
  simp [width, pow_add, mul_comm]

variable {d k i : ℕ}

private theorem enough (h : Large d k) (a : ℕ) :
    8 * (block k:ℝ)^2 * width (a+size k) ≤ width (a+d) / 2 := by
  have h₁ : a+d+4*k+4 ≤ a+size k := by have := h.2; omega
  have h₂ := width_anti h₁
  calc
    _ ≤ 8 * (block k:ℝ)^2 * width (a+d+4*k+4) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by
      rw [width_add _ 4, width_add _ (4*k), width, width, width, pow_mul', block, size]
      push_cast
      field_simp
      ring

private theorem coarse (h : Large d k) :
    8*(block k:ℝ)^2 * width (size k) ≤ 1/2 := by
  have hh := enough h 0
  have hu : width d ≤ 1 := by simpa [width] using (width_anti (Nat.zero_le d))
  rw [zero_add, zero_add] at hh
  linarith

theorem resolution (h : Large d k) (lo : depth k ≤ i) (hi : i < depth (k+1)) :
    let b : ℝ := block k
    b * (b*width i) < 1/2 ∧
    (2*b+2)*width (precision k) < 1/2 ∧
    (2*b+2)*width (precision k) + b*(b*width (i+size k)) < width (i+d) := by
  let b : ℝ := block k
  have hb : 1 ≤ b := by unfold b; exact_mod_cast (show 1 ≤ block k from block_pos k)
  have hc : 2*b+2 ≤ 4*b^2 := by nlinarith
  have hbi := (size_le_depth k).trans lo
  have hwi := width_anti hbi
  have hwm : width (precision k) ≤ width (i+size k) :=
    width_anti (Nat.add_le_add_right hi.le _)
  have C : 8*b^2 * width (size k) ≤ 1/2 := coarse h
  have F : 8*b^2 * width (i+size k) ≤ width (i+d)/2 := enough h i
  have hm := mul_le_mul_of_nonneg_left hwm (show 0 ≤ 2*b+2 by positivity)
  have hc' := mul_le_mul_of_nonneg_right hc (width_pos (i+size k)).le
  have aux := mul_le_mul_of_nonneg_left (width_anti (Nat.le_add_left (size k) i))
    (show 0 ≤ 4*b^2 by positivity)
  have aux' := mul_le_mul_of_nonneg_left hwi (sq_nonneg b)
  change b * (b*width i) < _ ∧ (2*b+2)*_ < _ ∧ (2*b+2)*_ + b*(b*_) < _
  exact ⟨by linarith, by linarith, by linarith [width_pos (i+d)]⟩

end
end Knuth

