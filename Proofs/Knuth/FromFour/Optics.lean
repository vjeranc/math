import Proofs.Knuth.FromFour.Factorial

/-! Relate the cells of the input, its shifted mantissa and its image. -/
namespace Knuth.Code
open Box Real Set
noncomputable section

variable {a x y : ℝ} {H i j k l m n : ℕ}

theorem coord_upper (a : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |coord a x - coord a y| ≤ 2*|x-y| := by
  have H (u v : ℝ) (hu : u ≤ 1) : exp₂ u - exp₂ v ≤ 2*|u-v| := by
    have hu' : exp₂ u ≤ 2 :=
      (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq (by simp)
    have h := log_le_sub_one_of_pos (div_pos (ep v) (ep u))
    rw [log_div (ep _).ne' (ep _).ne',le_sub_iff_add_le,le_div_iff₀ (ep u)] at h
    have he (z : ℝ) : log (exp₂ z) = z * log 2 := log_rpow (by norm_num) _
    rw [he,he] at h
    have h' : (u-v)*log 2 ≤ |u-v| := by
      have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      exact (mul_le_mul_of_nonneg_right (le_abs_self (u-v)) (by linarith [logtwo] :
        0 ≤ log 2)).trans (mul_le_of_le_one_right (abs_nonneg _) (by linarith))
    linarith [mul_le_mul h' hu' (ep _).le (abs_nonneg _)]
  rw [coord,coord,sub_sub_sub_cancel_right,abs_sub_le_iff]
  exact ⟨H _ _ hx.2,by rw [abs_sub_comm];exact H _ _ hy.2⟩

theorem coord_lower (a : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |x-y| ≤ 2*|coord a x - coord a y| := by
  have h := (expand_exp (t:=0) ⟨le_rfl,zero_le_one⟩).2
  simp only [zero_add] at h
  rw [coord,coord,sub_sub_sub_cancel_right,abs_sub_le_iff]
  exact ⟨h x hx y hy,by rw [abs_sub_comm];exact h y hy x hx⟩

theorem floor_match {u v e : ℝ} (h : ∀ z : ℤ, e ≤ |u-z|)
    (h' : |u-v| < e) : ⌊u⌋ = ⌊v⌋ := by
  rw [abs_lt] at h'
  apply le_antisymm
  · apply Int.le_floor.mpr
    have hh := h ⌊u⌋
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le u))] at hh
    linarith
  apply Int.lt_add_one_iff.mp
  apply Int.floor_lt.mpr
  have hh := h (⌊u⌋+1)
  push_cast at hh ⊢
  have := Int.lt_floor_add_one u
  rw [abs_of_nonpos (by linarith : u - (↑⌊u⌋+1) ≤ 0)] at hh
  linarith

theorem guard_cell (g : Guard a H) (hi : H ≤ i) (hx : x ∈ witnesses (i+H))
    (h : |coord a x - y| ≤ 200*width (i+H)) :
    cell i (coord a x) = cell i y := by
  apply floor_match (g _ hi _ hx)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
  have he : (2:ℝ)^i*width (i+H) = width H := by rw [Nat.add_comm]; exact width_split H i
  linarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^i by positivity),width_pos H]

theorem mod_floor {u v : ℝ} {B : ℤ} (hm : ⌊u⌋ % B = ⌊v⌋ % B)
    (h : |u-v| + 1 ≤ B) : ⌊u⌋ = ⌊v⌋ := by
  have h₁ : (↑⌊v⌋:ℝ) - ⌊u⌋ < B ∧ (↑⌊u⌋:ℝ) - ⌊v⌋ < B := by
    constructor <;> linarith [Int.floor_le u,Int.floor_le v,Int.lt_floor_add_one u,
      Int.lt_floor_add_one v,le_abs_self (u-v),neg_le_abs (u-v)]
  have he : ⌊v⌋ - ⌊u⌋ < B ∧ ⌊u⌋ - ⌊v⌋ < B := by exact_mod_cast h₁
  have h₂ : ⌊v⌋-⌊u⌋ = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.modEq_iff_dvd.mp hm) (by omega)
  omega

theorem mod_cell (h : |x-y| ≤ 9 * width i) (he : cell i x % 16 = cell i y % 16) :
    cell i x = cell i y := by
  apply mod_floor he
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
  have hh : (2:ℝ)^i * width i = 1 := mul_inv_cancel₀ (by positivity)
  push_cast
  linarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^i by positivity)]

theorem zed_eq (a : ℝ) (x y : ℝ) (k : ℕ) :
    zed k x - zed k y = (2:ℝ)^k * (coord a x - coord a y) := by
  unfold zed coord
  ring

def turn (k : ℕ) (x y : ℝ) : ℤ := ⌊out k x⌋ - ⌊out k y⌋

def Same (k n : ℕ) (x y : ℝ) :=
  cell n (Int.fract (out k x)) = cell n (Int.fract (out k y))

theorem residual (hw : Window m k) (hx : x ∈ witnesses m) (hy : y ∈ witnesses m)
    (hkn : k ≤ n) (ho : Same k n x y) :
    |(zed k x-zed k y) - turn k x y + (x-y)| ≤ 41 * width k := by
  have H := close_of_cell ho
  have Hx := (coarse hw hx.1).1
  have Hy := (coarse hw hy.1).1
  unfold turn
  rw [Int.cast_sub]
  unfold Int.fract at H
  rw [abs_le] at H Hx Hy ⊢
  constructor <;> linarith [width_anti hkn]

theorem last_cell (hw : Window m k) (hx : x ∈ witnesses m) (hy : y ∈ witnesses m)
    (hn : m ≤ k+n) (ho : Same k n x y)
    (hi : k ≤ i+H) (hp : cell i (coord a x) = cell i (coord a y))
    (hr : ⌊out k x⌋ % (2^H+100) = ⌊out k y⌋ % (2^H+100))
    (hr' : cell m x % 16 = cell m y % 16) :
    cell m x = cell m y := by
  have hz : |zed k x - zed k y| ≤ (2:ℝ)^H := by
    rw [zed_eq a,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
    refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
      (close_of_cell hp) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add,width]
    field_simp
  have hf : ⌊out k x⌋ = ⌊out k y⌋ := by
    apply mod_floor hr
    have h₁ := (coarse hw hx.1).1
    have h₂ := (coarse hw hy.1).1
    rw [abs_le] at h₁ h₂ hz
    push_cast
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith [width_one k,hx.1.1,hx.1.2,hy.1.1,hy.1.2]
  have hclose := close_of_cell ho
  unfold Int.fract at hclose
  rw [hf,sub_sub_sub_cancel_right] at hclose
  have hl := fine hw hx.1 hy.1
  have gap : |zed k x - zed k y| ≤ 3 * width (m-k) := by
    linarith [width_anti (show m-k ≤ n by omega),width_anti (Nat.sub_le m k)]
  rw [zed_eq a,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^k)] at gap
  have hg : |coord a x-coord a y| ≤ 3*width m := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
    have he : (2:ℝ)^k * width m = width (m-k) := by
      simpa only [Nat.sub_add_cancel hw.le] using width_split (m-k) k
    linarith
  exact mod_cell (by linarith [coord_lower a hx.1 hy.1,width_pos m]) hr'

end
end Knuth.Code
