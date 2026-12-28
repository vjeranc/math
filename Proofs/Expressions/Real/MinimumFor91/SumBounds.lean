import Proofs.Expressions.Real.MinimumFor91.Steps

namespace ThreeFours.NinetyOne.Geo
open Nat hiding log
open QDomain Cancel QDomain.Growth
open Real (log)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {n m k a i j d b : ℕ} {X Y R Z q : ℚ}

theorem sum_window (wm : Writes 1 m) (l : 265 ≤ m) (bm : b ≤ m) (hr : 0 < R)
    (size : (m.factorial:ℚ) ≤ 6*R ∧ R ≤ 2*m.factorial)
    (v : 0 ≤ padicValRat 7 R ∧ padicValRat 7 R ≤ m) : Window m b (J R) := by
  have lower := len_mono (by positivity) size.1
  have upper := len_mono hr size.2
  rw [len_nat,len_mul (by norm_num) hr] at lower
  rw [len_mul (by norm_num) (by positivity),len_nat] at upper
  have s1 : len 6 ≤ 5 := by norm_num [len]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have s2 : len 2 ≤ 1 := by norm_num [len]; linarith [Growth.log_two.2]
  have t := log_fact_lower (show 0 < m by omega)
  have f := log_fact (show 0 < m by omega)
  have u : (0:ℝ) ≤ padicValRat 7 R := by exact_mod_cast v.1
  have r : (padicValRat 7 R:ℝ) ≤ m := by exact_mod_cast v.2
  have p := mul_le_mul r lambda.2.le (by linarith [lambda.1]) (by positivity)
  have z := mul_nonneg u (show 0 ≤ log 91 by linarith [lambda.1])
  have g : J R ≤ W m + 1 := by unfold J; linarith
  have e : W m - 6*m - 5 ≤ J R := by unfold J; linarith
  have w : 0 ≤ W m := mul_nonneg (by positivity) (Growth.log_nat (by omega))
  refine ⟨wm,bm,by linarith,?_,?_⟩
  · intro l
    have := W_big l
    have := large_W l
    exact .inr (.inl ⟨by linarith,by linarith⟩)
  · intro l u
    linarith [large_W l]

theorem sum_size (x : Entry m X) (y : Entry n Y) (l : 265 ≤ m) (lt : Y<X)
    (s : Split R X Y) : (m.factorial:ℚ) ≤ 6*R ∧ R ≤ 2*m.factorial := by
  obtain ⟨_,_,u,w,g⟩ := x.big (by omega)
  have ny := y.pos
  rcases s with rfl|rfl
  · constructor <;> linarith
  refine ⟨?_,by linarith⟩
  rcases lt_trichotomy n m with a|rfl|a
  · have b : 144*((m-1).factorial:ℚ) ≤ m.factorial := by
      have f : m.factorial=m*(m-1).factorial := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using factorial_succ (m-1)
      exact_mod_cast (show 144*(m-1).factorial ≤ m.factorial by
        rw [f]; exact Nat.mul_le_mul_right _ (by omega))
    have c : (n.factorial:ℚ) ≤ (m-1).factorial := by exact_mod_cast Nat.factorial_le (show n ≤ m-1 by omega)
    linarith [y.bounds.2.1]
  · have t := (y.big (by omega)).2.2.1
    have b : 5*(D n:ℚ) ≤ 2*n.factorial := by exact_mod_cast (der_bounds (show 3 ≤ n by omega)).2
    rcases u with rfl|rfl <;> rcases t with rfl|rfl <;> linarith
  · have h := (y.big (by omega)).2.2.2.1
    have t : 3*(m.factorial:ℚ) ≤ n.factorial := by
      have p := Nat.factorial_le (show m+1 ≤ n by omega)
      rw [factorial_succ] at p
      exact_mod_cast (Nat.mul_le_mul_right _ (show 3 ≤ m+1 by omega)).trans p
    linarith

theorem Split.lower {t : ℕ} [Fact t.Prime] (s : Split R X Y) (hr : 0 < R) :
    min (padicValRat t X) (padicValRat t Y) ≤ padicValRat t R := by
  rcases s with rfl|rfl
  · exact padicValRat.min_le_padicValRat_add hr.ne'
  exact diffmin t (sub_ne_zero.mp hr.ne')

theorem Split.val {t : ℕ} [Fact t.Prime] (s : Split R X Y) (x : Digit X) (y : Digit Y)
    (hr : 0 < R) (ne : padicValRat t X ≠ padicValRat t Y) :
    padicValRat t R = min (padicValRat t X) (padicValRat t Y) := by
  rcases s with rfl|rfl
  · exact padicValRat.add_eq_min hr.ne' x.1.ne' y.1.ne' ne
  exact diffval t x.1.ne' y.1.ne' (sub_ne_zero.mp hr.ne') ne

theorem Split.full (s : Split R X Y) (hr : 0 < R) (x : Ray X a i) (y : Ray Y b j) :
    Full R (min a b) := by
  intro t _ _ l
  exact (lt_min (present x (le_min_iff.mp l).1) (present y (le_min_iff.mp l).2)).trans_le (s.lower hr)

theorem seed_p (u : Ray X b i) (v : Ray Z a j) (z : Digit Z) (hr : 0 < R)
    (h : Linked R (Z^(2^k:ℕ))) (vp : p R = p X) (v7 : padicValRat 7 R = padicValRat 7 X) :
    2 ≤ 2^k ∧ a < b ∧ Ratio a b (↑(2^k:ℕ)) := by
  have e := h.p_eq hr (pow_pos z.1 _)
  rw [vp,u.values.1,p_pow,v.values.1] at e
  have hd : 0 < (2^k:ℕ) := by positivity
  have f := f199_bounds a
  have := v.base.2
  by_cases sm : (2:ℕ)^k = 1
  · have hp : p X=p Z := by rw [u.values.1,v.values.1]; rw [sm] at e; simpa using e
    have l := eq_of_P u v hp
    apply (h.seven hr (pow_pos z.1 _)).elim
    rw [sm,pow_one,v7,u.values.2.2.1,v.values.2.2.1,l]
  have t := mul_lt_mul_of_pos_right (show (1:ℤ) < ↑(2^k:ℕ) by omega)
    (show (0:ℤ) < f199 a by omega)
  have l : a < b := by
    by_contra! h
    rcases h.eq_or_lt with rfl|h
    · omega
    have := seed_gap u.base.1 v.base.1 u.base.2 h
    omega
  have g : f199 b = (2^k:ℕ)*f199 a := by exact_mod_cast e
  exact ⟨by omega,l,natural_ratio v.base u.base hd (by rw [mul_assoc]; omega) (by omega)⟩

theorem Ggap (x : Wrote a) (y : Wrote b) (l : a < b) : g a+1 < g b := by
  have u := digit_gap y.1 x.1 y.2 l
  have := x.2
  have := v_bounds 2 a (by decide)
  have := v_bounds 2 b (by decide)
  have := v_bounds 11 a (by decide)
  have := v_bounds 11 b (by decide)
  change v 2 a-v 11 a+1 < v 2 b-v 11 b
  omega

theorem seed_g (x : Wrote b) (y : Wrote a)
    (eq : (↑(2^k:ℕ):ℤ)*g a=g b ∨ (↑(2^k:ℕ):ℤ)*g a=g b+1)
    (ne : (2:ℕ)^k=1 → False) : 2 ≤ 2^k ∧ a < b ∧ Ratio a b (↑(2^k:ℕ)) := by
  have hd : 0 < (2^k:ℕ) := by positivity
  have pos : 100 ≤ g a := by
    have := y.2
    have := v_bounds 2 a (by decide)
    have := v_bounds 11 a (by decide)
    change 100 ≤ v 2 a - v 11 a
    omega
  have ne' : (2:ℕ)^k ≠ 1 := ne
  refine ⟨by omega,?_,ratioG y x hd eq⟩
  have f := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ ↑(2^k:ℕ) by omega) (by omega : 0 ≤ g a)
  by_contra! l
  rcases l.eq_or_lt with rfl|l
  · omega
  have := Ggap x y l
  omega

theorem sum_end (v : Ray Z a i) (z : Digit Z) (hr : 0 < R)
    (h : Linked R (Z^(2^k:ℕ))) (wb : Wrote b) (f : Full R b)
    (s : 2 ≤ 2^k ∧ a < b ∧ Ratio a b (↑(2^k:ℕ))) (w : Window m b (J R)) : False := by
  obtain ⟨n,t⟩ := outer_peak v wb s.2.1 h hr z.1 f
  have e := h.height hr (pow_pos z.1 _)
  rw [J_pow] at e
  exact exclude_peak t v.base wb s.1 s.2.2 w e

end ThreeFours.NinetyOne.Geo
