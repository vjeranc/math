import Proofs.Knuth.FromFour.Optics

/-! The dictionary consists only of shifts of the representatives at
this horizon. It need not describe the infinite language of all witnesses. -/
namespace Knuth.Code
open Box Finset
noncomputable section
open Classical

def dictionary (X : Finset ℝ) (f : ℝ → ℝ) (m : ℕ) :=
  (range (m+1) ×ˢ X).image (fun p => tail p.1 (f p.2))

variable {a x y : ℝ} {w H i j k l m n : ℕ} {X W : Finset ℝ} {f : ℝ → ℝ}

theorem dict_size (X : Finset ℝ) (f : ℝ → ℝ) (m : ℕ) :
    (dictionary X f m).card ≤ (m+1)*X.card :=
  card_image_le.trans (by rw [card_product,card_range])

private theorem local_prediction {r : ℕ} (hi : w ≤ j)
    (hx : ∀ s ≤ j, tail s x ∈ W) (hy : ∀ s ≤ j, tail s y ∈ W)
    (h : cell j x = cell j y)
    (gx : ¬Bad W w r j x) (gy : ¬Bad W w r j y) :
    cell (j+r) x = cell (j+r) y := by
  by_contra hn
  have hw : Covers (↑W : Set ℝ) (w+r) W := fun z hz => ⟨z,hz,rfl⟩
  have hxy : w ≤ score W w r j x + score W w r j y := by
    unfold score
    rw [← sum_add_distrib]
    conv_lhs => rw [show w = ∑ _u ∈ range w, (1:ℕ) by simp]
    apply sum_le_sum
    intro u hu
    have hu' := mem_range.mp hu
    apply split_loss hw (hx (j-u) (Nat.sub_le _ _)) (hy (j-u) (Nat.sub_le _ _)) hu'.le
    · rw [cell_tail,cell_tail,Nat.sub_add_cancel (by omega : u ≤ j),h,
        cell_mono h (Nat.sub_le j u)]
    · rw [cell_tail,cell_tail,show j-u+(u+r)=j+r by omega,cell_mono h (Nat.sub_le j u)]
      exact fun he => hn (by omega)
  unfold Bad at gx gy
  omega

def error (X : Finset ℝ) (f : ℝ → ℝ) (m w H k : ℕ) : Test :=
  fun i x => Bad (dictionary X f m) w (2*H) (i-H+k) (f x)

theorem shifted_prediction (hx : x ∈ X) (hy : y ∈ X) (hj : w ≤ i-H) (hm : k+(i-H) ≤ m)
    (h : cell (i-H) (tail k (f x)) = cell (i-H) (tail k (f y)))
    (gx : ¬error X f m w H k i x) (gy : ¬error X f m w H k i y) :
    cell (i-H+2*H) (tail k (f x)) = cell (i-H+2*H) (tail k (f y)) := by
  let W := dictionary X f m
  have hd (z : ℝ) (hz : z ∈ X) (s : ℕ) (hs : s ≤ i-H) : tail s (tail k (f z)) ∈ W := by
    rw [tail_add]
    exact mem_image.mpr ⟨(k+s,z),mem_product.mpr ⟨mem_range.mpr (by omega),hz⟩,rfl⟩
  apply local_prediction hj (hd x hx) (hd y hy) h
  · unfold Bad
    rw [score_tail _ _ _ hj]
    exact gx
  unfold Bad
  rw [score_tail _ _ _ hj]
  exact gy

private theorem floor_turn (g : Guard a H) (hw : Window m k)
    (hx : x ∈ witnesses m) (hy : y ∈ witnesses m)
    (hkn : k ≤ n) (ho : Same k n x y) (hi : H ≤ i) (hik : i ≤ k) (hm : k+i ≤ m)
    (hp : cell i (coord a x) = cell i (coord a y)) :
    cell (i-H) ((2:ℝ)^k * coord a x) =
    cell (i-H) ((2:ℝ)^k * coord a y + (turn k x y:ℝ)) := by
  have h₁ := residual hw hx hy hkn ho
  have h₂ := (coord_lower a hx.1 hy.1).trans
    (mul_le_mul_of_nonneg_left (close_of_cell hp) (by norm_num))
  have h₃ : |(2:ℝ)^k * coord a x - ((2:ℝ)^k * coord a y + turn k x y)| ≤ 43 * width i := by
    rw [zed_eq a,mul_sub,abs_le] at h₁
    rw [abs_le] at h₂ ⊢
    constructor <;> linarith [width_anti hik]
  apply floor_match (e:=256 * width H)
  · intro z
    rw [← mul_assoc,← pow_add]
    exact g _ (by have := hw.large;omega) _ (witness_mono (by omega) hx) z
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(i-H))]
  have he : (2:ℝ)^(i-H) * width i = width H := by
    simpa only [Nat.add_sub_of_le hi] using width_split H (i-H)
  linarith [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2:ℝ)^(i-H)),width_pos H]

private theorem split_turn {u v : ℝ} (z : ℤ)
    (h : cell j u = cell j (v + (z:ℝ))) :
    ⌊u⌋ = ⌊v⌋ + z ∧ cell j (Int.fract u) = cell j (Int.fract v) := by
  have H := cell_mono h (Nat.zero_le j)
  simp only [cell,pow_zero,one_mul,Int.floor_add_intCast] at H
  refine ⟨H,?_⟩
  have he (t : ℝ) : cell j (Int.fract t) = cell j t - 2^j*⌊t⌋ := by
    simpa [tail,cell] using cell_tail 0 j t
  rw [he,he,H,h]
  have h' : cell j (v+(z:ℝ)) = cell j v + (2:ℤ)^j*z := by
    unfold cell
    rw [mul_add]
    conv_rhs => rw [← Int.floor_add_intCast]
    push_cast
    rfl
  rw [h']
  ring

theorem child (g : Guard a H) (hw : Window m k)
    (hx : x ∈ X) (hy : y ∈ X) (hX : ∀ t ∈ X, t ∈ witnesses m)
    (hkn : k ≤ n) (ho : Same k n x y) (hi : H ≤ i) (hw' : w ≤ i-H) (hik : i+H ≤ k)
    (hm : 2*k ≤ m) (hp : cell i (coord a x) = cell i (coord a y))
    (gx : ¬error X (coord a) m w H k i x) (gy : ¬error X (coord a) m w H k i y) :
    cell (i+1) (coord a x) = cell (i+1) (coord a y) := by
  have hx' := hX x hx
  have hy' := hX y hy
  obtain ⟨he,hc⟩ := split_turn _ (floor_turn g hw hx' hy' hkn ho hi (by omega) (by omega) hp)
  have hc' : cell (i-H) (tail k (coord a x)) = cell (i-H) (tail k (coord a y)) := hc
  have hl := shifted_prediction hx hy hw' (by omega) hc' gx gy
  rw [show i-H+2*H=i+H by omega] at hl
  have h₁ := close_of_cell hl
  have h₂ := residual hw hx' hy' hkn ho
  rw [zed_eq a,mul_sub,abs_le] at h₂
  unfold tail Int.fract at h₁
  rw [he,Int.cast_add,abs_le] at h₁
  have hh : |x-y| ≤ 42 * width (i+H) := by
    rw [abs_le]
    constructor <;> linarith [width_anti hik]
  have hw₁ : width (i+1+H) = width (i+H)/2 := by
    rw [show i+1+H=i+H+1 by omega,width_add]
    norm_num [width]
    ring
  apply guard_cell g (by omega) (witness_mono (by have := hw.large; omega) hx')
  rw [hw₁]
  linarith [coord_upper a hx'.1 hy'.1,width_pos (i+H)]

end
end Knuth.Code
