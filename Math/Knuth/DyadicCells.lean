import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Dyadic cells, their widths and the binary tails left after discarding a prefix.
The packing and decoding arguments both recover a nearby cell from its residue.
-/
namespace Knuth
noncomputable section

/-- Index of the half-open dyadic interval of width 2⁻ⁱ containing x. -/
def cell (i : ℕ) (x : ℝ) : ℤ := ⌊(2 : ℝ)^i * x⌋

def width (i : ℕ) : ℝ := ((2 : ℝ)^i)⁻¹

theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

theorem width_anti {i j : ℕ} (h : i ≤ j) : width j ≤ width i :=
  by simpa only [one_div, width] using one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^i) (pow_le_pow_right₀ (by norm_num) h)

theorem width_le_one (i : ℕ) : width i ≤ 1 := by
  simpa [width] using width_anti (Nat.zero_le i)

theorem width_add (i j : ℕ) : width (i+j) = width i * width j := by
  simp [width, pow_add, mul_comm]

theorem Box.width_split (j m : ℕ) : (2:ℝ)^m * width (j+m) = width j := by
  rw [width,width,pow_add]
  field_simp

theorem close_of_cell {i : ℕ} {x y : ℝ} (h : cell i x = cell i y) :
    |x - y| ≤ width i := by
  have hx := Int.floor_le ((2:ℝ)^i * x)
  have hy := Int.floor_le ((2:ℝ)^i * y)
  have hx' := Int.lt_floor_add_one ((2:ℝ)^i * x)
  have hy' := Int.lt_floor_add_one ((2:ℝ)^i * y)
  unfold cell at h
  rw [h] at hx hx'
  rw [width, ← one_div, le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos
    (by positivity : 0 < (2:ℝ)^i), ← abs_mul, abs_le]
  constructor <;> linarith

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

/-- Equal residues determine the floors when they differ by less than the modulus. -/
theorem Code.mod_floor {u v : ℝ} {B : ℤ} (hm : ⌊u⌋ % B = ⌊v⌋ % B)
    (h : |u-v| + 1 ≤ B) : ⌊u⌋ = ⌊v⌋ := by
  have h₁ : (↑⌊v⌋:ℝ) - ⌊u⌋ < B ∧ (↑⌊u⌋:ℝ) - ⌊v⌋ < B := by
    constructor <;> linarith [Int.floor_le u,Int.floor_le v,Int.lt_floor_add_one u,
      Int.lt_floor_add_one v,le_abs_self (u-v),neg_le_abs (u-v)]
  have he : ⌊v⌋ - ⌊u⌋ < B ∧ ⌊u⌋ - ⌊v⌋ < B := by exact_mod_cast h₁
  have h₂ : ⌊v⌋-⌊u⌋ = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.modEq_iff_dvd.mp hm) (by omega)
  omega

/-- At distance at most d cell widths the two floors differ by less than d + 1.
A modulus at least that large suffices to tell the cells apart. -/
theorem cell_eq_of_mod_eq {x y d : ℝ} {i : ℕ} {B : ℤ}
    (h : |x - y| ≤ d * width i) (hd : d + 1 ≤ B)
    (he : cell i x % B = cell i y % B) : cell i x = cell i y := by
  apply Code.mod_floor he
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
  apply le_trans _ hd
  apply add_le_add_left
  rw [width, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm] at h
  exact h

/-- Four residue bits suffice for the nine-cell errors in packing and decoding. -/
theorem Code.mod_cell {x y : ℝ} {i : ℕ} (h : |x - y| ≤ 9 * width i)
    (he : cell i x % 16 = cell i y % 16) : cell i x = cell i y :=
  cell_eq_of_mod_eq h (by norm_num) he

def tail (j : ℕ) (x : ℝ) : ℝ := Int.fract ((2:ℝ)^j*x)

private theorem scaled_tail (s i : ℕ) (x : ℝ) :
    (2:ℝ)^i * tail s x = (2:ℝ)^(s+i)*x - (↑((2:ℤ)^i * cell s x) : ℝ) := by
  simp only [tail, cell, Int.fract, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

theorem tail_add (j s : ℕ) (x : ℝ) : tail s (tail j x) = tail (j+s) x := by
  change Int.fract ((2:ℝ)^s * tail j x) = _
  rw [scaled_tail, Int.fract_sub_intCast]
  rfl

theorem cell_tail (s i : ℕ) (x : ℝ) :
    cell i (tail s x) = cell (s+i) x - (2:ℤ)^i * cell s x := by
  change Int.floor ((2:ℝ)^i * tail s x) = _
  rw [scaled_tail, Int.floor_sub_intCast]
  rfl

end
end Knuth
