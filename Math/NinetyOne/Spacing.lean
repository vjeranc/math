import Math.NinetyOne.Height

namespace ThreeFours.NinetyOne.Geo
open Nat hiding log log_pow
open QDomain Cancel QDomain.Growth
open Real (log log_pow log_mul)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
local notation "D" => numDerangements
variable {n m k a i j d b : ℕ} {X Y R Z q : ℚ} {u r : ℝ}

theorem credit (x : Wrote a) : a ≤ 265*f199 a ∧ 198*f199 a ≤ a := by
  have t := f199_bounds a
  by_cases h : 800 ≤ a
  · omega
  obtain ⟨n,w,g⟩ := x.1.origin x.2
  have b := g.input x.2
  have z := (g.bounds b).1
  have l : n < 7 := by
    by_contra! h
    have := Nat.factorial_le h
    rw [show factorial 7=5040 by decide] at this
    omega
  obtain rfl : n=6 := by omega
  rcases g with rfl|rfl <;> norm_num [show D 6=265 by decide,show factorial 6=720 by decide] at t ⊢ <;> omega

def Ratio (a b : ℕ) (r : ℝ) : Prop :=
  (b:ℝ) ≤ 3*r*a ∧ r*a ≤ 3*b

theorem creditR (x : Wrote a) :
    (a:ℝ) ≤ 265*f199 a ∧ 198*(f199 a:ℝ) ≤ a :=
  ⟨by exact_mod_cast (credit x).1,by exact_mod_cast (credit x).2⟩

theorem ratioP (x : Wrote a) (y : Wrote b) (hr : 0 < r)
    (lo : (f199 b:ℝ) ≤ 2*r*f199 a) (hi : r*f199 a ≤ 2*f199 b) : Ratio a b r := by
  obtain ⟨s,t⟩ := creditR x
  obtain ⟨l,u⟩ := creditR y
  constructor
  · linarith [mul_le_mul_of_nonneg_left t hr.le,mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) (f199 a))]
  linarith [mul_le_mul_of_nonneg_left s hr.le,Nat.cast_nonneg (α:=ℝ) (f199 b)]

theorem natural_ratio (x : Wrote a) (y : Wrote b) (hd : 0 < d)
    (lo : f199 b ≤ 2*d*f199 a) (hi : d*f199 a ≤ 2*f199 b) : Ratio a b d :=
  ratioP x y (by positivity) (by exact_mod_cast lo) (by exact_mod_cast hi)

theorem ratioG (x : Wrote a) (y : Wrote b) (hd : 0 < d)
    (eq : (d:ℤ)*g a = g b ∨ (d:ℤ)*g a = g b+1) : Ratio a b d := by
  have f {a : ℕ} (u : Wrote a) : (a:ℤ)*2 ≤ 5*g a + 5 ∧ g a ≤ (a:ℤ) ∧ 100 ≤ g a := by
    have := v_bounds 2 a (by decide)
    have := v_bounds 11 a (by decide)
    have := u.2
    change _ ≤ 5 * (v 2 a - v 11 a) + 5 ∧ v 2 a - v 11 a ≤ _ ∧ 100 ≤ v 2 a - v 11 a
    omega
  have ha := f x
  have hb := f y
  have a1 := mul_le_mul_of_nonneg_left ha.1 (Int.natCast_nonneg d)
  have a2 := mul_le_mul_of_nonneg_left ha.2.1 (Int.natCast_nonneg d)
  have a3 := mul_le_mul_of_nonneg_left ha.2.2 (Int.natCast_nonneg d)
  have lo : (b:ℤ) ≤ 3*d*a := by rcases eq with eq|eq <;> nlinarith
  have hi : (d:ℤ)*a ≤ 3*b := by rcases eq with eq|eq <;> nlinarith
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

/-- A one-digit input has no logarithmic scale between its predecessor
and the next factorial. This is the common separation test. -/
theorem forbidden (ha : Wrote a) (wm : Writes 1 m) (wn : Writes 1 n) (lg : A 3 ≤ n)
    (lt : n < m) (seed : (a:ℝ) ≤ log n)
    (lo : (a:ℝ)*log m ≤ 9 * W n) (up : W n ≤ 27*a*log m) : False := by
  have bn := large3.trans lg
  have ln := log_large lg
  have lm := Growth.log_mono (by omega : 0 < n) lt.le
  obtain ⟨t,wt,v⟩ := wm.origin (by omega)
  have ht := v.input (by omega)
  have u := unary_log ht v
  by_cases sm : n ≤ 3*t
  · have l := Growth.log_mono (by omega : 0 < n) sm
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at l
    norm_num at l
    have lt0 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    have p : 0 ≤ log t := Growth.log_nat (by omega)
    have b : log n ≤ 2*log t := by linarith
    have q := mul_le_mul (by exact_mod_cast sm : (n:ℝ) ≤ 3*t) b (by linarith) (by positivity)
    have r := mul_le_mul_of_nonneg_right (show (265:ℝ) ≤ a by exact_mod_cast ha.2)
      (by linarith : 0 ≤ log m)
    have f : (6:ℝ) ≤ t := by exact_mod_cast ht
    have g : 100*(t:ℝ) ≤ t*log t := by nlinarith
    unfold W at *
    linarith
  have f : 20*log t ≤ 9*log n := by
    rcases gap wn wt lg (by omega) with z|z
    · have := z.bounds; omega
    exact z
  have z := tiny_W lg (by omega) f
  have a1 := mul_le_mul_of_nonneg_right seed (by linarith : 0 ≤ log m)
  have a2 := mul_le_mul_of_nonneg_right (show 1000000*log m ≤ n by linarith) (by linarith : 0 ≤ log n)
  have := large_W lg
  unfold W at *
  linarith

theorem distant (ha : Wrote a) (hb : Wrote b) (wm : Writes 1 m) (wn : Writes 1 n)
    (lg : A 3 ≤ n) (lt : n < m) (seed : (a:ℝ) ≤ log n) (far : 20*log n ≤ 9*log m)
    (bm : b ≤ m) (hr : 0 < r) (s : Ratio a b r)
    (lo : W m ≤ 3*r*W n) (up : r*W n ≤ 3*W m) : False := by
  have big := large3.trans lg
  have ml := lg.trans lt.le
  have lm := log_large ml
  have ln := log_large lg
  have an : (265:ℝ) ≤ a := by exact_mod_cast ha.2
  have poor : (m:ℝ) ≤ 3*r*n := by
    apply le_of_mul_le_mul_right _ (show 0 < log m by linarith)
    unfold W at lo
    linarith [mul_le_mul_of_nonneg_left (Growth.log_mono (by omega : 0 < n) lt.le)
      (by positivity : 0 ≤ 3*r*n)]
  have near : (m:ℝ) ≤ 3*b := by
    by_contra! h
    have h' : 3*b < m := by exact_mod_cast h
    have t : 20*log b ≤ 9*log m := by
      rcases gap wm hb.1 ml (by omega) with e|e
      · have := e.bounds; omega
      exact e
    have nb := Growth.tiny ml far
    have bb := Growth.tiny ml t
    have r1 : r ≤ 3*b := by nlinarith [s.2]
    have r2 := mul_le_mul_of_nonneg_right r1 (Nat.cast_nonneg (α:=ℝ) n)
    have f : (100:ℝ)*n^2 ≤ m := by nlinarith [sq_nonneg (n:ℝ)]
    have g : (100:ℝ)*b^2 ≤ m := by nlinarith [sq_nonneg (b:ℝ)]
    have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    nlinarith [sq_nonneg ((b:ℝ)-n)]
  apply forbidden ha wm wn lg lt seed
  · have lb : r*a ≤ 3*(m:ℝ) := s.2.trans (by exact_mod_cast Nat.mul_le_mul_left 3 bm)
    have u := mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α:=ℝ) a)
    have v := mul_le_mul_of_nonneg_right lb (by linarith [large_W lg] : 0 ≤ W n)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast (show 0 < m by omega))
    unfold W at u v ⊢
    linarith
  · have ub : (m:ℝ) ≤ 9*r*a := by linarith [s.1]
    have u := mul_le_mul_of_nonneg_right up (Nat.cast_nonneg (α:=ℝ) a)
    have v := mul_le_mul_of_nonneg_right ub (by linarith [large_W lg] : 0 ≤ W n)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast (show 0 < m by omega))
    unfold W at u v ⊢
    linarith

end
end ThreeFours.NinetyOne.Geo
