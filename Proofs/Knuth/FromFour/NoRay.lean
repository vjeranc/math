import Proofs.Knuth.FromFour.Rays
import Proofs.Knuth.FromFour.Packing

/-!
Two consecutive coefficients suffice to fill a grid of ratios. This
avoids a separate density theorem about the logarithms of factorials.
-/
namespace Knuth
open Real Set
noncomputable section

private theorem scale_coeff (H t : ℝ) (l : ℤ) (d : ℕ) :
    coeff (exp₂ (t+l)) H d = exp₂ l * coeff (exp₂ t) H d := by
  rw [eadd,coeff,coeff]
  ring

private theorem normalize_coeff {H : ℝ} (h : 0 < H) (t : ℝ) (d : ℕ) :
    ∃ l : ℤ, 1 ≤ coeff (exp₂ (t+l)) H d ∧ coeff (exp₂ (t+l)) H d ≤ 2 := by
  let u := coeff (exp₂ t) H d
  have hp : 0 < u := by unfold u coeff; have := ep t; positivity
  let z := logb 2 u
  have hu : exp₂ z = u := Real.rpow_logb (by norm_num) (by norm_num) hp
  have he : coeff (exp₂ (t + (↑(-⌊z⌋):ℝ))) H d = exp₂ (Int.fract z) := by
    rw [scale_coeff,Int.cast_neg,Int.fract,sub_eq_neg_add,eadd,hu]
  refine ⟨-⌊z⌋,?_⟩
  rw [he]
  refine ⟨one_le_rpow (by norm_num) (Int.fract_nonneg _),?_⟩
  exact (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (Int.fract_lt_one z)).le.trans_eq (by simp)

private theorem consecutive (t H : ℝ) (d k : ℕ) (l : ℤ) :
    coeff (exp₂ (t + (↑(l + (k:ℤ)):ℝ))) H (d+1) =
      ((2:ℝ)^k * H / (d+1)) * coeff (exp₂ (t+l)) H d := by
  rw [Int.cast_add,Int.cast_natCast,← add_assoc,eadd (t+l),enat,coeff,coeff,
    Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

private theorem approximate_ratio {H r : ℝ} (hH : 0 < H)
    (hr : 1 ≤ r) (hr' : r ≤ 2) (m : ℕ) :
    ∃ d k : ℕ, 0 < d ∧ 0 < (2:ℝ)^k * H / (d+1) ∧ (2:ℝ)^k * H / (d+1) ≤ r ∧
      r - (2:ℝ)^k * H / (d+1) ≤ width m := by
  have hp : 0 < r := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*(2:ℝ)^m*r/H) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ hH, ← lt_div_iff₀ hp] at hk
  let d := ⌊(2:ℝ)^k * H/r⌋₊
  have hd : (2*(2:ℝ)^m) ≤ d := by
    have hh := Nat.le_floor (n:=2*2^m) (a:=(2:ℝ)^k*H/r) (by push_cast; exact hk.le)
    change 2*2^m ≤ d at hh
    exact_mod_cast hh
  have hd' : 0 < d := by exact_mod_cast ((show (0:ℝ)<2*2^m by positivity).trans_le hd)
  have hc : (d:ℝ)+1 > 0 := by positivity
  have hi : (2:ℝ)^k*H/r < d+1 := Nat.lt_floor_add_one _
  have lo : (d:ℝ) ≤ (2:ℝ)^k*H/r := Nat.floor_le (by positivity)
  rw [div_lt_iff₀ hp] at hi
  rw [le_div_iff₀ hp] at lo
  refine ⟨d,k,hd',by positivity,(div_le_iff₀ hc).mpr (by linarith),?_⟩
  have hh : r - (2:ℝ)^k*H/(d+1) ≤ 2/(d+1) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hc]
    linarith
  refine hh.trans ?_
  rw [width, ← one_div, div_le_div_iff₀ hc (by positivity)]
  linarith

theorem ratio_grid {t a : ℝ} {p : ℕ} (ha : a ≠ 0) (hp : 0 < p)
    (ray : ∀ n : ℕ, t + a / ((2:ℝ)^p)^n ∈ phases) {r : ℝ} (hr : 1 ≤ r)
    (hr' : r ≤ 2) (m : ℕ) :
    ∃ u v : ℝ, Seen u ∧ Seen v ∧ 0 ≤ u ∧ u ≤ 4 ∧ 1 ≤ v ∧ v ≤ 2 ∧
      |u-r*v| ≤ 2*width m := by
  let H := |Real.log 2*a|
  have hH : 0 < H := abs_pos.mpr (mul_ne_zero
    (Real.log_pos (by norm_num : (1:ℝ)<2)).ne' ha)
  obtain ⟨d,k,hd,hq,hqr,he⟩ := approximate_ratio hH hr hr' m
  obtain ⟨l,hv,hv'⟩ := normalize_coeff hH t d
  refine ⟨_,_,ray_magnitudes ha hp ray (l+k) (Nat.succ_pos d),
    ray_magnitudes ha hp ray l hd,?_⟩
  rw [consecutive]
  let q := (2:ℝ)^k*H/(d+1)
  let v := coeff (exp₂ (t+l)) H d
  change 0 ≤ q*v ∧ q*v ≤ 4 ∧ 1 ≤ v ∧ v ≤ 2 ∧ |q*v-r*v| ≤ 2*width m
  have hq' : 0 < q := hq
  have hv₀ : 0 ≤ v := le_trans zero_le_one hv
  have hq₂ : q ≤ 2 := hqr.trans hr'
  refine ⟨mul_nonneg hq'.le hv₀,?_,hv,hv',?_⟩
  · exact (mul_le_mul hq₂ hv' hv₀ (by norm_num)).trans_eq (by norm_num)
  rw [← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hqr),abs_of_nonneg hv₀,mul_comm]
  exact mul_le_mul hv' he (sub_nonneg.mpr hqr) (by norm_num)

private theorem localize {z : ℝ} (h : Seen z) (hz : 0 ≤ z) (hz' : z ≤ 4) :
    ∃ x ∈ phases ∩ Icc 0 6, ∃ y ∈ phases ∩ Icc 0 6, x-y=z := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  have ha := phases_add hx (-⌊y⌋)
  have hb := phases_fract hy
  rw [Int.cast_neg] at ha
  have h₁ := Int.fract_nonneg y
  have h₂ := Int.fract_lt_one y
  have eq : x + -(⌊y⌋:ℝ) - Int.fract y = z := by unfold Int.fract; linarith
  exact ⟨_,⟨ha,by linarith,by linarith⟩,_,⟨hb,h₁,by linarith⟩,eq⟩


private def grid (n i : ℕ) : ℝ := 1 + (i:ℝ)*width n

private theorem grid_range {n i : ℕ} (h : i < 2^n) : 1 ≤ grid n i ∧ grid n i ≤ 2 := by
  have hh : (i:ℝ) ≤ 2^n := by exact_mod_cast h.le
  unfold grid
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (width_pos _).le)
  · have H := mul_le_mul_of_nonneg_right hh (width_pos n).le
    rw [width,mul_inv_cancel₀ (by positivity)] at H
    unfold width
    linarith

private theorem grid_unique {n i j : ℕ} (h : |grid n i - grid n j| ≤ 10*width (n+4)) :
    i = j := by
  have hw : width (n+4) = width n/16 := by rw [width_add]; norm_num [width]; ring
  rw [hw,grid,grid,add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_pos (width_pos _)] at h
  by_contra he
  have hh : 1 ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne he with h'|h'
    · have h₁ : (i:ℝ)+1 ≤ j := by exact_mod_cast h'
      exact le_abs.mpr (Or.inr (by linarith))
    · have h₁ : (j:ℝ)+1 ≤ i := by exact_mod_cast h'
      exact le_abs.mpr (Or.inl (by linarith))
  linarith [mul_le_mul_of_nonneg_right hh (width_pos n).le, width_pos n]

private theorem ratio_close {r r' u u' v v' δ : ℝ}
    (hr : 1 ≤ r) (hr' : r ≤ 2) (hv : 1 ≤ v')
    (h : |u-r*v| ≤ 2*δ) (h' : |u'-r'*v'| ≤ 2*δ)
    (hu : |u-u'| ≤ 2*δ) (ht : |v-v'| ≤ 2*δ) : |r-r'| ≤ 10*δ := by
  have hd : 0 ≤ δ := by linarith [abs_nonneg (u-u')]
  have ha : |r*(v-v')| ≤ 4*δ := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ r)]
    exact (mul_le_mul hr' ht (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  refine (le_mul_of_one_le_right (abs_nonneg _) hv).trans ?_
  rw [← abs_of_nonneg (show 0 ≤ v' by linarith), ← abs_mul,abs_le]
  rw [abs_le] at h h' hu ha
  constructor <;> linarith

theorem ray_count {t a : ℝ} {p : ℕ} (ha : a ≠ 0) (hp : 0 < p)
    (ray : ∀ n : ℕ, t + a / ((2:ℝ)^p)^n ∈ phases)
    (n : ℕ) (s : Finset ℤ) (hs : ∀ x ∈ phases ∩ Icc 0 6, cell (n+4) x ∈ s) :
    2^n ≤ s.card^4 := by
  let m := n+4
  let A := phases ∩ Icc 0 6
  have h (i : Fin (2^n)) : ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, ∃ w ∈ A,
      1 ≤ z-w ∧ |x-y-grid n i*(z-w)| ≤ 2*width m := by
    obtain ⟨hl,hr⟩ := grid_range i.isLt
    obtain ⟨u,v,hu,hv,hu₁,hu₂,hv₁,hv₂,hh⟩ := ratio_grid ha hp ray hl hr m
    obtain ⟨x,hx,y,hy,eq⟩ := localize hu hu₁ hu₂
    obtain ⟨z,hz,w,hw,eq'⟩ := localize hv (by linarith) (by linarith)
    exact ⟨x,hx,y,hy,z,hz,w,hw,by rwa [eq'],by rwa [eq,eq']⟩
  choose x hx y hy z hz w hw hv he using h
  let f (i : Fin (2^n)) : ↥s × ↥s × ↥s × ↥s :=
    (⟨_,hs _ (hx i)⟩,⟨_,hs _ (hy i)⟩,⟨_,hs _ (hz i)⟩,⟨_,hs _ (hw i)⟩)
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    apply grid_unique
    have H (a b c d : ℝ) (ha : cell m a = cell m c) (hb : cell m b = cell m d) :
        |(a-b)-(c-d)| ≤ 2*width m := by
      have ha' := close_of_cell ha
      have hb' := close_of_cell hb
      rw [abs_le] at ha' hb' ⊢
      constructor <;> linarith
    have hi := grid_range i.isLt
    exact ratio_close hi.1 hi.2 (hv j) (he i) (he j)
      (H _ _ _ _ (congrArg (fun u => u.1.val) hij) (congrArg (fun u => u.2.1.val) hij))
      (H _ _ _ _ (congrArg (fun u => u.2.2.1.val) hij) (congrArg (fun u => u.2.2.2.val) hij))
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at hc
  exact hc.trans_eq (by ring)

theorem no_ray (pb : PrefixBound) : NoRay := by
  intro t a p ha hp ray
  obtain ⟨N,hN⟩ := pb
  let n := N + 100
  obtain ⟨s,hs,hc⟩ := hN (n+4) (by unfold n; omega)
  have h := ray_count ha hp ray n s hc
  let b := Nat.log 2 s.card
  have he : n ≤ 4*(b+1) := by
    have ht : s.card^4 ≤ (2^(b+1))^4 :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.card).le 4
    rw [← pow_mul, Nat.mul_comm (b+1)] at ht
    exact le_of_not_gt (fun hn => (Nat.pow_lt_pow_right (by decide : 1 < 2) hn).not_ge (h.trans ht))
  have hle : 100 ≤ n := by unfold n; omega
  have hh : 20 ≤ b := by omega
  have hs' : b^2 ≤ n+4 := (Nat.pow_le_pow_right (by omega : 0 < b)
    (by decide : 2 ≤ 32)).trans hs
  nlinarith

end
end Knuth
