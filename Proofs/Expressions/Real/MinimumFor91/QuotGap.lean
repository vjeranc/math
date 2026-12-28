import Proofs.Expressions.Real.MinimumFor91.Flat

namespace ThreeFours.NinetyOne.Geo
open Nat hiding log log_pow
open QDomain Cancel QDomain.Growth
open Real (log log_pow)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
local notation "D" => numDerangements
variable {n m k a i j d b c : ℕ} {X Y R Z q : ℚ}

theorem first_seeds (x : Wrote b) :
    b=265 ∨ b=720 ∨ b=133496 ∨ b=362880 ∨ D 24 ≤ b := by
  obtain ⟨t,w,u⟩ := x.1.origin x.2
  have g := u.input x.2
  have h := w.oneShape.natural.size
  rcases (show t=6 ∨ t=9 ∨ 24 ≤ t by omega) with rfl|rfl|l
  · rcases u with rfl|rfl <;> decide
  · rcases u with rfl|rfl <;> decide
  right; right; right; right
  rcases u with rfl|rfl
  · exact (show D 24 ≤ factorial 24 by decide).trans (Nat.factorial_le l)
  exact l.eq_or_lt.elim (fun f => by rw [f]) (fun f => (der_gt f (by omega)).le)

theorem log24 (h : D 24 ≤ b) : 50 ≤ log b := by
  have u := Growth.log_mono (by decide : 0 < 2^74) ((by decide : 2^74 ≤ D 24).trans h)
  rw [Nat.cast_pow,log_pow] at u; norm_num at u
  linarith [Real.log_two_gt_d9]

theorem log720 (h : a ≤ 720) (l : 0 < a) : log a ≤ 7 := by
  have u := Growth.log_mono l (h.trans (by decide : 720 ≤ 2^10))
  rw [Nat.cast_pow,log_pow] at u; norm_num at u
  linarith [Growth.log_two.2]

theorem medium_gap (x : Wrote b) (y : Wrote a) (lt : a<b) (lg : D 24 ≤ b) :
    Paired b a ∨ (log a ≤ 0.52 * log b) := by
  obtain ⟨t,wt,u⟩ := x.1.origin x.2
  obtain ⟨s,ws,v⟩ := y.1.origin y.2
  have ht := u.input x.2
  have hs := v.input y.2
  have t24 : 24 ≤ t := by
    by_contra! h
    have := wt.oneShape.natural.size
    have g := Nat.factorial_le (show t ≤ 9 by omega)
    have f := (u.bounds ht).2.1
    exact (by decide : ¬ D 24 ≤ factorial 9) (lg.trans (f.trans g))
  rcases lt_trichotomy s t with l|rfl|l
  · right
    by_cases sm : t=24
    · have := ws.oneShape.natural.size
      have g := (v.bounds hs).2.1.trans (Nat.factorial_le (show s ≤ 9 by omega))
      have z := Growth.log_mono (by have := y.2; omega : 0 < a)
        (g.trans (by decide : factorial 9 ≤ 2^19))
      rw [Nat.cast_pow,log_pow] at z; norm_num at z
      linarith [Growth.log_two.2,log24 lg]
    have big : 265 ≤ t := by have := wt.oneShape.natural.size; omega
    have g : (5:ℝ)*s ≤ 2*t := by exact_mod_cast digit_gap wt ws big l
    have ux := (unary_log hs v).2
    have ut := (unary_log ht u).1
    have lgs := Growth.log_mono (by omega : 0 < s) l.le
    have l1 := mul_le_mul_of_nonneg_left lgs (Nat.cast_nonneg (α:=ℝ) s)
    have l2 := mul_le_mul_of_nonneg_right g (Growth.log_nat (by omega : 0 < t))
    have l3 := mul_le_mul_of_nonneg_left (log_base big) (Nat.cast_nonneg (α:=ℝ) t)
    have z : (265:ℝ) ≤ t := by exact_mod_cast big
    unfold W at ux ut
    linarith
  · have h := der_bounds (show 3 ≤ s by omega)
    left
    rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> first | exact ⟨s,hs,rfl,rfl⟩ | omega
  · have h := Nat.factorial_le (show t+1 ≤ s by omega)
    rw [Nat.factorial_succ] at h
    have := Nat.mul_le_mul_right t.factorial (show 3 ≤ t+1 by omega)
    have := u.bounds ht
    have := v.bounds hs
    omega

theorem dyadic_gap (s : ℕ) {n : ℕ} (u : (2:ℕ)^n < 2^s) (v : (2:ℕ)^s < 2^(n+1)) : False := by
  have f := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp u
  have g := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp v
  omega

theorem no_paired (ha : Wrote a) (hb : Wrote b) (pa : Paired b a) (big : D 24 ≤ b)
    (e : (f199 b:ℤ) - p Y = (↑(2^k:ℕ):ℤ)*f199 a)
    (h : p Y=0 ∨ ∃ c i, Ray Y c i) (hy : p Y < f199 b) : False := by
  have hu := pa.bounds
  have lg : 1000000 ≤ b := (by decide : 1000000 ≤ D 24).trans big
  have v := f199_bounds a
  have w := f199_bounds b
  have g : p Y = f199 a ∨ (0 ≤ p Y ∧ 2*p Y < f199 a) := by
    rcases h with z|⟨c,i,t⟩
    · omega
    rw [t.values.1] at hy ⊢
    have l : c < b := by
      by_contra! l
      rcases l.eq_or_lt with rfl|l
      · omega
      have := seed_gap hb.1 t.base.1 hb.2 l; omega
    have := digit_gap hb.1 t.base.1 hb.2 l
    rcases lt_trichotomy c a with lt|rfl|lt
    · have := seed_gap t.base.1 ha.1 t.base.2 lt; omega
    · omega
    have := digit_gap t.base.1 ha.1 t.base.2 lt; omega
  have f : (0:ℤ) < f199 a := by omega
  rcases g with g|g
  · apply dyadic_gap k (n:=0)
    · apply (Nat.cast_lt (α:=ℤ)).mp; apply lt_of_mul_lt_mul_right _ f.le
      norm_num only [pow_zero,Nat.cast_one]; omega
    · apply (Nat.cast_lt (α:=ℤ)).mp; apply lt_of_mul_lt_mul_right _ f.le
      norm_num only [show (2:ℕ)^(0+1)=2 by decide,Nat.cast_ofNat]; omega
  apply dyadic_gap k (n:=1)
  · apply (Nat.cast_lt (α:=ℤ)).mp; apply lt_of_mul_lt_mul_right _ f.le
    norm_num only [pow_one,Nat.cast_ofNat]; omega
  · apply (Nat.cast_lt (α:=ℤ)).mp; apply lt_of_mul_lt_mul_right _ f.le
    norm_num only [show (2:ℕ)^(1+1)=4 by decide,Nat.cast_ofNat]; omega

theorem quotient_short (ha : Wrote a) (hb : Wrote b) (lt : a<b) (big : D 24 ≤ b)
    (e : (f199 b:ℤ) - p Y = (↑(2^k:ℕ):ℤ)*f199 a)
    (h : p Y=0 ∨ ∃ c i, Ray Y c i) (hy : p Y < f199 b) (ny : 0 ≤ p Y) :
    (↑(2^k:ℕ):ℝ)*J a.factorial ≤ 0.54*W b := by
  have lg := (medium_gap hb ha lt big).resolve_left (fun g => no_paired ha hb g big e h hy)
  have f := log24 big
  have q : (↑(2^k:ℕ):ℝ)*f199 a ≤ f199 b := by
    exact_mod_cast (show (↑(2^k:ℕ):ℤ)*f199 a ≤ f199 b by omega)
  have aa := ha.2
  have lower := log_base aa
  have ne : Entry a (a.factorial:ℚ) := .fact ha.1 (by omega)
  have u := mul_le_mul_of_nonneg_left (J_upper ne (by omega)) (Nat.cast_nonneg (α:=ℝ) (2^k:ℕ))
  have g := (creditR hb).2
  have w : (0:ℝ) ≤ b := by positivity
  unfold W at *
  by_cases small : a ≤ 720
  · have av := (creditR ha).1
    have t := mul_le_mul_of_nonneg_left av (Nat.cast_nonneg (α:=ℝ) (2^k:ℕ))
    have t1 : (↑(2^k:ℕ):ℝ)*a ≤ 2*b := by linarith
    have s := mul_le_mul t1 (log720 small (by omega)) (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left f w]
  have la : 133496 ≤ a := by
    have := first_seeds ha
    have : 133496 ≤ D 24 := by decide
    omega
  have p := f199_bounds a
  have ab : (a:ℝ) ≤ 200*f199 a := by exact_mod_cast (show a ≤ 200*f199 a by omega)
  have t := mul_le_mul_of_nonneg_left ab (Nat.cast_nonneg (α:=ℝ) (2^k:ℕ))
  have t1 : (↑(2^k:ℕ):ℝ)*a ≤ 1.02*b := by linarith
  have s := mul_le_mul t1 lg (by linarith) (by positivity)
  linarith [mul_le_mul_of_nonneg_left f w]

end ThreeFours.NinetyOne.Geo
