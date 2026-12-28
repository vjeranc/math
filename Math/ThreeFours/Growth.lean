import Math.Shared.FactorialRatio
import Math.ThreeFours.Cancellation

set_option autoImplicit false

/-! ## Logarithmic sizes and the gaps between possible inputs -/

/-! Explicit bounds for logarithms. We use a deliberately coarse Stirling
estimate and the exact recursion for the valuation of a factorial. -/
namespace ThreeFours.QDomain.Growth
open Real Cancel
set_option maxHeartbeats 800000
noncomputable section

def len (X : ℚ) : ℝ := log (X:ℝ)
def P (X : ℚ) : ℝ := (p X : ℝ)
def R (X : ℚ) : ℝ := (r X : ℝ)
def V (X : ℚ) : ℝ := (padicValRat 2 X : ℝ)
def rho (X : ℚ) : ℝ := len X / P X
def W (a : ℕ) : ℝ := a * log a

theorem len_nat (a : ℕ) : len a = log a := by simp [len]

theorem len_mul {X Y : ℚ} (hx : 0 < X) (hy : 0 < Y) : len (X*Y) = len X + len Y := by
  simp only [len,Rat.cast_mul]
  exact log_mul (by exact_mod_cast hx.ne') (by exact_mod_cast hy.ne')

theorem len_pow (X : ℚ) (d : ℕ) : len (X^d) = d*len X := by simp [len,log_pow]

theorem len_zpow (X : ℚ) (d : ℤ) : len (X^d) = d*len X := by simp [len,log_zpow]

theorem len_div {X Y : ℚ} (hx : 0 < X) (hy : 0 < Y) : len (X/Y) = len X - len Y := by
  simp only [len,Rat.cast_div]
  exact log_div (by exact_mod_cast hx.ne') (by exact_mod_cast hy.ne')

theorem len_mono {X Y : ℚ} (hx : 0 < X) (xy : X ≤ Y) : len X ≤ len Y :=
  log_le_log (by exact_mod_cast hx) (by exact_mod_cast xy)

theorem log_mono {a b : ℕ} (ha : 0 < a) (ab : a ≤ b) : log a ≤ log b :=
  log_le_log (by exact_mod_cast ha) (by exact_mod_cast ab)

theorem log_two : 0.6 < log 2 ∧ log 2 < 0.7 :=
  ⟨by linarith [log_two_gt_d9],by linarith [log_two_lt_d9]⟩

theorem log_nat {a : ℕ} (ha : 0 < a) : 0 ≤ log a := log_nonneg (by exact_mod_cast ha)

theorem log_fact_lower {a : ℕ} (ha : 0 < a) :
    W a - a ≤ log a.factorial := by
  have l := log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ 2*Real.pi)
  unfold W
  linarith [Stirling.le_log_factorial_stirling ha.ne',log_nat ha]

theorem log_fact_upper {a : ℕ} (ha : 0 < a) :
    log a.factorial ≤ W a - a + log a + 1 := by
  unfold W
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a = 0
    · subst a; simp
    have ap : 0 < (a:ℝ) := by positivity
    have pos : 0 < (a:ℝ)+1 := by positivity
    have t := log_le_sub_one_of_pos (div_pos ap pos)
    rw [log_div ap.ne' pos.ne',le_sub_iff_add_le,le_div_iff₀ pos] at t
    have aux := ih (by omega)
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_succ]
    linarith

theorem log_fact {a : ℕ} (ha : 0 < a) : log a.factorial ≤ W a := by
  unfold W at *
  have s := log_fact_upper ha
  unfold W at s
  linarith [log_le_sub_one_of_pos (by positivity : 0 < (a:ℝ))]

theorem large2 : 1000000000 ≤ A 2 := by rw [A_eq]; decide +kernel

theorem large3 : 1000000000 ≤ A 3 := large2.trans (A_mono (by decide))

theorem log_large {a : ℕ} (ha : A 3 ≤ a) : 1000000 ≤ log a := by
  have s : 1000000000 ≤ A 2 := large2
  have ls : 2 ≤ log (A 2) := by
    have h := log_mono (by decide : 0 < 2^4) (by omega : 2^4 ≤ A 2)
    rw [Nat.cast_pow,log_pow] at h
    norm_num at h
    linarith [log_two.1]
  have z : (1000000000:ℝ) ≤ A 2 := by exact_mod_cast s
  rw [A_succ 2] at ha
  apply le_trans _ (log_mono (Nat.factorial_pos _) ha)
  have f := log_fact_lower (show 0 < A 2 by omega)
  unfold W at f
  nlinarith

theorem log_step {n : ℕ} (hn : 3 ≤ n) : 100*log (A n) < log (A (n+1)) := by
  have h := A_mono hn
  have lg := log_large h
  have l : (1000000000:ℝ) ≤ A n := by exact_mod_cast large3.trans h
  rw [A_succ]
  have f := log_fact_lower (show 0 < A n from lt_of_lt_of_le (by decide) (large3.trans h))
  unfold W at f
  nlinarith

theorem log_sq {a : ℕ} (h : A 3 ≤ a) : 100000000 * (log a)^2 ≤ a := by
  have la := log_large h
  have pa := large3.trans h
  have e := pow_div_factorial_le_exp (log a) (by linarith) 4
  rw [exp_log (by positivity)] at e
  norm_num [Nat.factorial] at e
  have t := mul_le_mul_of_nonneg_right (show (2400000000:ℝ) ≤ (log a)^2 by nlinarith)
    (sq_nonneg (log a))
  linarith

local instance prime199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance prime59 : Fact (Nat.Prime 59) := ⟨by decide⟩

theorem legendre {a : ℕ} (ha : 0 < a) :
    (a:ℝ) ≤ 198*(f199 a:ℝ) + 200*(log a + 1) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases sm : a < 199
    · have h : (a:ℝ) ≤ 199 := by exact_mod_cast sm.le
      linarith [log_nat ha,Nat.cast_nonneg (α:=ℝ) (f199 a)]
    have pm : 0 < a/199 := by omega
    have z := ih (a/199) (Nat.div_lt_self ha (by decide)) pm
    have loggap : log (↑(a/199:ℕ)) + 1 ≤ log a := by
      have u := log_mono (by omega : 0 < 2^2*(a/199)) (by omega : 2^2*(a/199) ≤ a)
      rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow] at u
      norm_num at u
      linarith [log_two.1]
    have f : f199 a = f199 (a/199) + a/199 := by
      unfold f199
      rw [Nat.factorization_def _ (by norm_num : Nat.Prime 199),
        Nat.factorization_def _ (by norm_num : Nat.Prime 199),
        ← padicValNat_mul_div_factorial a,padicValNat_factorial_mul]
    have low : (a:ℝ) ≤ 199*(↑(a/199:ℕ):ℝ)+198 := by
      exact_mod_cast (show a ≤ 199*(a/199)+198 by omega)
    rw [f,Nat.cast_add]
    linarith

theorem level_bounds {X : ℚ} (w : Atom X) : 0 ≤ P X ∧ P X ≤ R X ∧ R X ≤ 7*P X := by
  have h := level w
  suffices 0 ≤ p X ∧ p X ≤ r X ∧ r X ≤ 7*p X by
    unfold P R
    exact_mod_cast this
  generalize p X = a, r X = b at *
  cases h with
  | low => norm_num
  | @high i wi hi =>
    have t := f199_bounds i
    have lo := padicValNat_mul_div_factorial (p:=59) i
    rw [padicValNat_factorial_mul] at lo
    have up := Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 59) i
    rw [Nat.factorization_def _ (by decide : Nat.Prime 59)] at up
    omega

end
end ThreeFours.QDomain.Growth

namespace ThreeFours.QDomain.Growth
open Real Cancel
set_option maxHeartbeats 1000000
noncomputable section
local notation "D" => numDerangements

theorem input_large {a t j : ℕ} (hj : 2 ≤ j) (ha : A (j+1) ≤ a) (u : UnaryPair t a) :
    A j ≤ t := by
  have big := large2.trans (A_mono hj)
  rw [A_succ] at ha
  have hh : 265 ≤ a := by have := Nat.self_le_factorial (A j); omega
  have ht := u.input hh
  by_contra! h
  exact ((Nat.factorial_lt (by omega : 0 < t)).mpr h).not_ge (ha.trans (u.bounds ht).2.1)

theorem unary_log {a t : ℕ} (ht : 6 ≤ t) (u : UnaryPair t a) :
    W t - t - 2 ≤ log a ∧ log a ≤ W t := by
  obtain ⟨lo,hi,h⟩ := u.bounds ht
  have t0 : 0 < t := by omega
  have a0 : 0 < a := by omega
  have f := log_mono (Nat.factorial_pos t) lo
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at f
  norm_num at f
  exact ⟨by linarith [log_fact_lower t0,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)],
    (log_mono a0 hi).trans (log_fact t0)⟩

theorem log_large2 {t : ℕ} (ht : A 2 ≤ t) : 20 ≤ log t := by
  have h := log_mono (by decide : 0 < 2^34) (le_trans (by rw [A_eq]; decide +kernel : 2^34 ≤ A 2) ht)
  rw [Nat.cast_pow,log_pow] at h
  norm_num at h
  linarith [log_two.1]

def Paired (a b : ℕ) := ∃ i : ℕ, 6 ≤ i ∧ a=i.factorial ∧ b=D i

theorem Paired.bounds {a b : ℕ} (h : Paired a b) :
    36*a ≤ 100*b ∧ 100*b ≤ 38*a := by
  obtain ⟨i,hi,rfl,rfl⟩ := h
  exact tight (by omega)

theorem gap {a b : ℕ} (x : Writes 1 a) (y : Writes 1 b) (ha : A 3 ≤ a)
    (lt : b < a) : Paired a b ∨ 20 * log b ≤ 9 * log a := by
  have la := large3.trans ha
  obtain ⟨t,wt,u⟩ := x.origin (by omega)
  have ht := input_large (by decide : 2 ≤ 2) ha u
  have tt := large2.trans ht
  have ut := unary_log (by omega : 6 ≤ t) u
  have lg := log_large2 ht
  have lo : 9*(t:ℝ)*log t ≤ 10*log a := by
    have m : (1000000000:ℝ) ≤ t := by exact_mod_cast tt
    unfold W at ut
    nlinarith
  by_cases hb : 265 ≤ b
  · obtain ⟨s,ws,v⟩ := y.origin hb
    have hs := v.input hb
    rcases lt_trichotomy s t with l|rfl|l
    · right
      have g : (5:ℝ)*s ≤ 2*t := by exact_mod_cast digit_gap wt ws (by omega) l
      have ux := (unary_log hs v).2
      have lgs := log_mono (by omega : 0 < s) l.le
      unfold W at ux
      have l1 := mul_le_mul_of_nonneg_left lgs (Nat.cast_nonneg (α:=ℝ) s)
      have l2 := mul_le_mul_of_nonneg_right g (log_nat (by omega : 0 < t))
      linarith [log_large ha]
    · have h := der_bounds (show 3 ≤ s by omega)
      left
      rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> first | exact ⟨s,hs,rfl,rfl⟩ | omega
    · have h := Nat.factorial_le (show t+1 ≤ s by omega)
      rw [Nat.factorial_succ] at h
      have := Nat.mul_le_mul_right t.factorial (show 3 ≤ t+1 by omega)
      have := u.bounds (by omega)
      have := v.bounds hs
      omega
  right
  rcases Nat.eq_zero_or_pos b with rfl|bp
  · simp; linarith [log_large ha]
  have ub : (b:ℝ) < 265 := by exact_mod_cast (show b < 265 by omega)
  linarith [log_large ha,log_le_sub_one_of_pos (by positivity : 0 < (b:ℝ))]

theorem tiny {a b : ℕ} (ha : A 3 ≤ a) (h : 20*log b ≤ 9*log a) :
    1000000 * (b:ℝ)^2 * log a ≤ a := by
  have aa := large3.trans ha
  rcases Nat.eq_zero_or_pos b with rfl|pos
  · simp
  have l := log_large ha
  have ub := Real.exp_le_exp.mpr (show 2*log b + log a/10 ≤ log a by linarith)
  rw [exp_add,show 2*log b = log ((b:ℝ)^2) by rw [log_pow]; norm_num,
    exp_log (by positivity),exp_log (by positivity)] at ub
  have e := pow_div_factorial_le_exp (log a/10) (by linarith) 4
  norm_num [Nat.factorial] at e
  have t : 1000000 * log a ≤ exp (log a/10) := by
    have f := mul_le_mul_of_nonneg_right (show (1000000000000:ℝ) ≤ (log a)^2 by nlinarith)
      (sq_nonneg (log a))
    linarith [show log a ≤ (log a)^2 by nlinarith]
  linarith [mul_le_mul_of_nonneg_left t (sq_nonneg (b:ℝ))]

end
end ThreeFours.QDomain.Growth

namespace ThreeFours.QDomain.Growth
open Real Cancel
set_option maxHeartbeats 1000000
noncomputable section
local notation "D" => numDerangements
local instance profilePrime199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance profilePrime59 : Fact (Nat.Prime 59) := ⟨by decide⟩
variable {a b : ℕ} {X Y : ℚ}

theorem log_entry (x : Entry a X) :
    W a - a - 45 ≤ len X ∧ len X ≤ W a + 24 := by
  have up := len_mono x.pos x.bounds.2.1
  have lo := len_mono (by positivity : 0 < (a.factorial:ℚ)) x.bounds.2.2
  rw [len_mul (by norm_num) (by positivity),len_nat] at up
  rw [len_nat,len_mul (by norm_num) x.pos] at lo
  have f : len 45 ≤ 44 := by norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<45)]
  have g : len 24 ≤ 23 := by norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)]
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · norm_num [W] at *; constructor <;> linarith
  constructor <;> linarith [log_fact_lower ha,log_fact ha]

theorem precise (x : Entry a X) (ha : A 3 ≤ a) :
    0.9999*W a ≤ len X ∧ len X ≤ W a := by
  have l := large3.trans ha
  have f : (1000000000:ℝ) ≤ a := by exact_mod_cast l
  have ap : 0 < a := by omega
  have e := (len_mono x.pos (x.big ap).2.2.2.2)
  rw [len_nat] at e
  have lo := (log_entry x).1
  refine ⟨?_,e.trans (log_fact ap)⟩
  unfold W at *
  nlinarith [log_large ha]

theorem factP (a : ℕ) : P a.factorial = f199 a := by
  unfold P p f199
  rw [padicValRat.of_nat,Nat.factorization_def _ (by norm_num : Nat.Prime 199)]
  norm_cast

theorem fact_rho (ha : A 3 ≤ a) :
    198*(log a-1) ≤ rho a.factorial ∧ rho a.factorial ≤ 198*(log a-1)+1 := by
  have n := large3.trans ha
  have la := log_large ha
  have t := f199_bounds a
  have q : 0 < (f199 a:ℝ) := by exact_mod_cast (show 0 < f199 a by omega)
  have f : 198*(f199 a:ℝ) ≤ a := by exact_mod_cast (show 198*f199 a ≤ a by omega)
  have g : (a:ℝ) ≤ 200*(f199 a:ℝ) := by exact_mod_cast (show a ≤ 200*f199 a by omega)
  unfold rho
  rw [len_nat,factP,le_div_iff₀ q,div_le_iff₀ q]
  have ap : 0 < a := by omega
  have l := log_fact_lower ap
  have h := log_fact_upper ap
  unfold W at l h
  constructor
  · linarith [mul_le_mul_of_nonneg_right f (show 0 ≤ log a-1 by linarith)]
  · have m := mul_le_mul_of_nonneg_right (legendre ap) (show 0 ≤ log a-1 by linarith)
    linarith [log_sq ha,show log a ≤ (log a)^2 by nlinarith]

theorem P_ge (h : 0 < p X) : 1 ≤ P X := by
  unfold P; exact_mod_cast h

theorem by_der (hx : Table.Digit (D a)) (hp : 0 < p (D a)) :
    a%2=1 ∧ 2*P (D a) ≤ log a := by
  have nz : D a ≠ 0 := by intro h; rw [h] at hp; simp [p] at hp
  have ge := P_ge hp
  obtain ⟨_,u,_⟩ := level_bounds hx.2
  unfold R r at u
  rw [padicValRat.of_nat,Int.cast_natCast] at u
  have h : 0 < padicValNat 59 (D a) := by
    exact_mod_cast (by linarith : (0:ℝ) < padicValNat 59 (D a))
  have ev := two_large hx.2
  unfold r at ev
  rw [padicValRat.of_nat,padicValRat.of_nat] at ev
  have ee : 2 ∣ D a := padicValNat.dvd_of_ne_zero (by omega)
  have q := log_mono (by positivity) (Der.bound nz h)
  rw [Nat.cast_pow,log_pow] at q
  norm_num at q
  have l : 2 ≤ log 59 := by
    have t := log_le_log (by norm_num : (0:ℝ) < 2^4) (by norm_num : (2:ℝ)^4 ≤ 59)
    rw [log_pow] at t
    norm_num at t
    linarith [log_two.1]
  exact ⟨by have := derParity a; omega,by nlinarith⟩

theorem der_rho (ha : A 3 ≤ a) (hx : Table.Digit (D a)) (hp : 0 < p (D a))
    (x : Entry a (D a)) :
    (a:ℝ) ≤ rho (D a) ∧ rho (D a) ≤ W a := by
  have h := by_der hx hp
  have g := P_ge hp
  have q := precise x ha
  have l := log_large ha
  unfold rho
  rw [le_div_iff₀ (by linarith : 0 < P (D a)),div_le_iff₀ (by linarith : 0 < P (D a))]
  have m : 0 ≤ W a := mul_nonneg (by positivity) (by linarith)
  refine ⟨?_,q.2.trans (le_mul_of_one_le_right m g)⟩
  unfold W at q m
  linarith [mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α:=ℝ) a)]

theorem index_le (x : Entry a X) (hx : Table.Digit X) (hp : 0 < p X) :
    P X ≤ (a:ℝ) := by
  by_cases sm : a=0
  · subst a
    have z := x.bounds.2.1
    norm_num at z
    have h := magnitude hx.2
    rw [abs_of_nonneg hx.1] at h
    rcases h with ⟨n,w,rfl⟩|rfl|rfl|rfl
    · have nz : 0 < n := by exact_mod_cast x.pos
      have h : n ≤ 24 := by exact_mod_cast z
      unfold p at hp
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (by omega : ¬199 ∣ n)] at hp
      omega
    all_goals exact (False.elim ((by decide +kernel : ¬ _) hp))
  have ap : 0 < a := by omega
  rcases (x.big ap).2.2.1 with rfl|rfl
  · rw [factP]; exact_mod_cast (show f199 a ≤ a by have := f199_bounds a; omega)
  · linarith [(by_der hx hp).2, log_le_sub_one_of_pos (by positivity : 0 < (a:ℝ)),
      Nat.cast_nonneg (α:=ℝ) a]

theorem rho_low (x : Entry a X) (ha : A 3 ≤ a) (hx : Table.Digit X) (hp : 0 < p X) :
    100 * log a ≤ rho X := by
  have h := large3.trans ha
  have l := log_large ha
  rcases (x.big (by omega)).2.2.1 with rfl|rfl
  · linarith [(fact_rho ha).1]
  · have d := der_rho ha hx hp x
    nlinarith [log_sq ha]

end
end ThreeFours.QDomain.Growth

namespace ThreeFours.QDomain.Growth
open Real Cancel
set_option maxHeartbeats 1000000
noncomputable section
local notation "D" => numDerangements
variable {a b : ℕ} {X Y : ℚ}

theorem mixed (wa : Writes 1 a) (ha : A 4 ≤ a) (hb : A 3 ≤ b)
    (y : Entry b (D b)) (hy : Table.Digit (D b)) (py : 0 < p (D b)) :
    rho (D b) ≤ 12 * log a ∨ 2000 * log a ≤ rho (D b) := by
  have lg := large3.trans (A_mono (by decide : 3 ≤ 4))
  have lb := large3.trans hb
  obtain ⟨t,wt,u⟩ := wa.origin (by omega)
  have ht := input_large (by decide : 2 ≤ 3) ha u
  have n := large3.trans ht
  have tn : (1000000000:ℝ) ≤ t := by exact_mod_cast n
  have tl := log_large ht
  have h := unary_log (by omega : 6 ≤ t) u
  have d := der_rho hb hy py y
  by_cases sm : b ≤ 3*t
  · left
    have ub := log_mono (by omega : 0 < b) sm
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at ub
    norm_num at ub
    have m : log b ≤ 2*log t := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    have r := mul_le_mul (by exact_mod_cast sm : (b:ℝ) ≤ 3*t) m
      (log_nat (by omega)) (by positivity)
    unfold W at *
    nlinarith
  right
  have wb := (y.big (by omega)).2.1
  have g : 20*log t ≤ 9*log b := by
    rcases gap wb wt hb (by omega) with f|f
    · have := f.bounds
      omega
    exact f
  have q := tiny hb g
  have q' := mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ (t:ℝ)^2 by nlinarith)
    (log_nat (by omega : 0 < b))
  have q'' := mul_le_mul_of_nonneg_left (log_mono (by omega : 0 < t) (by omega : t ≤ b))
    (Nat.cast_nonneg (α:=ℝ) t)
  unfold W at h
  linarith [Nat.cast_nonneg (α:=ℝ) b]

theorem tiny_W {a b : ℕ} (ha : A 3 ≤ a) (lt : b < a) (g : 20*log b ≤ 9*log a) :
    1000000 * W b ≤ a := by
  rcases Nat.eq_zero_or_pos b with rfl|bp
  · simp [W]
  have h := tiny ha g
  have l := log_large ha
  have q := mul_le_mul_of_nonneg_right (show (b:ℝ) ≤ (b:ℝ)^2 by
    have k : 1 ≤ (b:ℝ) := by exact_mod_cast bp
    nlinarith) (show 0 ≤ log a by linarith)
  unfold W
  linarith [mul_le_mul_of_nonneg_left (log_mono bp lt.le) (Nat.cast_nonneg (α:=ℝ) b)]

theorem far_order (x : Entry a X) (y : Entry b Y) (ha : A 4 ≤ a) (hb : A 4 ≤ b)
    (hx : Table.Digit X) (hy : Table.Digit Y) (px : 0 < p X) (py : 0 < p Y)
    (ne : p X ≠ p Y) (ba : b ≤ a) (u : rho X ≤ rho Y + 84)
    (v : rho Y ≤ rho X + 84) : False := by
  have ha3 := (A_mono (by decide : 3 ≤ 4)).trans ha
  have hb3 := (A_mono (by decide : 3 ≤ 4)).trans hb
  have lb := large3.trans hb3
  have wa := (x.big (by omega)).2.1
  have wb := (y.big (by omega)).2.1
  have la := log_large ha3
  have l := log_large hb3
  rcases (x.big (by omega)).2.2.1 with rfl|rfl <;>
    rcases (y.big (by omega)).2.2.1 with rfl|rfl
  · have lt : b < a := ba.lt_of_ne (by rintro rfl; exact ne rfl)
    have sp := digit_gap wa wb (by omega) lt
    have t := log_mono (by omega : 0 < 2*b) (by omega : 2*b ≤ a)
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at t
    norm_num at t
    linarith [log_two.1,(fact_rho ha3).1,(fact_rho hb3).2]
  · have q := fact_rho ha3
    rcases mixed wa ha hb3 y hy py with h|h <;> linarith
  · have q := fact_rho hb3
    rcases mixed wb hb ha3 x hx px with h|h <;> linarith
  · have lt : b < a := ba.lt_of_ne (by rintro rfl; exact ne rfl)
    rcases gap wa wb ha3 lt with h|h
    · obtain ⟨t,ht,eq,_⟩ := h
      have := (by_der hx px).1
      have dvd : 2 ∣ a := eq.symm ▸ Nat.dvd_factorial (by decide) (by omega)
      omega
    have aa : (1000000000:ℝ) ≤ a := by exact_mod_cast large3.trans ha3
    linarith [(der_rho ha3 hx px x).1,(der_rho hb3 hy py y).2,tiny_W ha3 lt h]

theorem far (x : Entry a X) (y : Entry b Y) (ha : A 4 ≤ a) (hb : A 4 ≤ b)
    (hx : Table.Digit X) (hy : Table.Digit Y) (px : 0 < p X) (py : 0 < p Y)
    (ne : p X ≠ p Y) (u : rho X ≤ rho Y + 84) (v : rho Y ≤ rho X + 84) : False := by
  rcases le_total b a with h|h
  · exact far_order x y ha hb hx hy px py ne h u v
  · exact far_order y x hb ha hy hx py px ne.symm h v u

end
end ThreeFours.QDomain.Growth

namespace ThreeFours.QDomain.Growth
open Real Cancel
set_option maxHeartbeats 1000000
noncomputable section
local instance aim199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance aim59 : Fact (Nat.Prime 59) := ⟨by decide⟩
variable {L k d : ℕ} {T Z B X Y : ℚ}

structure Aim (L : ℕ) (T : ℚ) : Prop where
  large : A 6 ≤ L
  pos : 0 < T
  unit : P T = 0
  many : L ≤ V T
  lower : 1000*V T ≤ R T
  upper : R T ≤ 1001*V T
  loglo : 1000000 ≤ len T
  loghi : len T ≤ 7*R T

theorem aim_any (hl : A 6 ≤ L) {d : ℕ} (dp : 0 < d) :
    Aim L ((Family.N L:ℚ)^d) := by
  have lg := (large3.trans (A_mono (by decide : 3 ≤ 6))).trans hl
  have gt := Family.grows L
  have np : 0 < Family.N L := by omega
  have tt := family_test (by omega : 9 ≤ L)
  have f : V ((Family.N L:ℚ)^d) = (d:ℝ)*L := by
    unfold V
    rw [padicValRat.pow,padicValRat.of_nat,← Nat.factorization_def _ Nat.prime_two,
      (Family.valuations L).1]
    push_cast; rfl
  have g : R ((Family.N L:ℚ)^d) = (d:ℝ)*(1000*L+1) := by
    unfold R r
    rw [padicValRat.pow,padicValRat.of_nat,← Nat.factorization_def _ (by decide : Nat.Prime 59),
      (Family.valuations L).2]
    push_cast; rfl
  have w : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have z : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  refine ⟨hl,by positivity,?_,?_,?_,?_,?_,?_⟩
  · unfold P p
    rw [padicValRat.pow,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd tt.separated.2]
    simp
  · rw [f]; nlinarith
  · rw [f,g]; nlinarith
  · rw [f,g]; nlinarith
  · rw [len_pow,len_nat]
    have h := log_mono (by omega : 0 < L) gt.le
    have := log_large ((A_mono (by decide : 3 ≤ 6)).trans hl)
    nlinarith
  have q := (Der.family (by omega : 9 ≤ L)).pow dp
  have u := log_mono (by positivity) q.small
  have v : R ((Family.N L:ℚ)^d) = padicValNat 59 ((Family.N L)^d) := by
    unfold R r
    rw [← Nat.cast_pow,padicValRat.of_nat,Int.cast_natCast]
  rw [len_pow,len_nat]
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,log_pow] at u
  simp only [Nat.cast_pow,log_pow,Nat.cast_ofNat] at u
  have l := log_le_log (by norm_num : (0:ℝ) < 59) (by norm_num : (59:ℝ) ≤ 2^6)
  rw [log_pow] at l
  norm_num at l
  rw [v]
  have hi : log 59 ≤ 4.2 := by linarith [log_two.2]
  linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) (padicValNat 59 (Family.N L^d))),
    Nat.cast_nonneg (α:=ℝ) (padicValNat 59 (Family.N L^d))]

theorem aim (hl : A 6 ≤ L) (k : ℕ) :
    Aim L ((Family.N L:ℚ)^(2^k:ℕ)) := aim_any hl (by positivity)

theorem Aim.vast (t : Aim L T) : 1000000000 ≤ L :=
  (large3.trans (A_mono (by decide : 3 ≤ 6))).trans t.large

theorem Aim.size (t : Aim L T) : 1000 * (L:ℝ) ≤ R T ∧ 1000000000 ≤ (L:ℝ) :=
  ⟨by linarith [t.lower,t.many],by exact_mod_cast t.vast⟩

theorem P_mul (x : 0 < X) (y : 0 < Y) : P (X*Y) = P X + P Y := by
  unfold P p; rw [padicValRat.mul x.ne' y.ne',Int.cast_add]

theorem R_mul (x : 0 < X) (y : 0 < Y) : R (X*Y) = R X + R Y := by
  unfold R r; rw [padicValRat.mul x.ne' y.ne',Int.cast_add]

theorem V_mul (x : 0 < X) (y : 0 < Y) : V (X*Y) = V X + V Y := by
  unfold V; rw [padicValRat.mul x.ne' y.ne',Int.cast_add]

theorem P_pow (X : ℚ) (d : ℕ) : P (X^d) = d * P X := by
  unfold P p; rw [padicValRat.pow]; push_cast; rfl

theorem R_pow (X : ℚ) (d : ℕ) : R (X^d) = d * R X := by
  unfold R r; rw [padicValRat.pow]; push_cast; rfl

theorem V_pow (X : ℚ) (d : ℕ) : V (X^d) = d * V X := by
  unfold V; rw [padicValRat.pow]; push_cast; rfl

theorem P_div (x : 0 < X) (y : 0 < Y) : P (X/Y) = P X - P Y := by
  unfold P p; rw [padicValRat.div x.ne' y.ne',Int.cast_sub]

theorem R_div (x : 0 < X) (y : 0 < Y) : R (X/Y) = R X - R Y := by
  unfold R r; rw [padicValRat.div x.ne' y.ne',Int.cast_sub]

theorem Aim.bridge (t : Aim L T) (z : 0 < Z) (b : 0 < B) (e : Table.Scale T Z B) :
    ∃ i : ℝ, (i=1 ∨ i= -1) ∧ i*P B = P Z ∧
      |i*R B - R Z| = R T ∧ |i*len B - len Z| = len T := by
  have lr : 0 ≤ R T := by linarith [t.size.1,t.size.2]
  have ll : 0 ≤ len T := by linarith [t.loglo]
  have p := t.unit
  rcases e with e|e|e
  · refine ⟨-1,.inr rfl,?_,?_,?_⟩
    · rw [e,P_mul b z] at p; linarith
    · rw [show -1*R B-R Z = -R T by rw [e,R_mul b z]; ring,abs_neg,abs_of_nonneg lr]
    · rw [show -1*len B-len Z = -len T by rw [e,len_mul b z]; ring,abs_neg,abs_of_nonneg ll]
  · refine ⟨1,.inl rfl,?_,?_,?_⟩
    · rw [e,P_mul t.pos z,p]; ring
    · rw [e,R_mul t.pos z,one_mul,add_sub_cancel_right,abs_of_nonneg lr]
    · rw [e,len_mul t.pos z,one_mul,add_sub_cancel_right,abs_of_nonneg ll]
  · refine ⟨1,.inl rfl,?_,?_,?_⟩
    · rw [e,P_mul t.pos b,p]; ring
    · rw [show 1*R B-R Z = -R T by rw [e,R_mul t.pos b]; ring,abs_neg,abs_of_nonneg lr]
    · rw [show 1*len B-len Z = -len T by rw [e,len_mul t.pos b]; ring,abs_neg,abs_of_nonneg ll]

theorem entry (h : Table.Digit X) (nx : 0 < X) : ∃ a : ℕ, Entry a X :=
  entry_of_write h.2.real nx

end
end ThreeFours.QDomain.Growth

/-! ## One projection for powers, products and quotients -/

namespace ThreeFours.QDomain.Growth
open Real Cancel
set_option maxHeartbeats 1500000
noncomputable section
local instance single199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance single59 : Fact (Nat.Prime 59) := ⟨by decide⟩
variable {L a d m : ℕ} {T Z B X Y : ℚ}

theorem log_minor {m : ℕ} (hm : 3 ≤ m) (ml : m+1 ≤ 6) (hl : A 6 ≤ L)
    (x : Entry a X) (ha : a ≤ A m) : len X ≤ log L + 24 := by
  have bound : X ≤ (24:ℚ)*A (m+1) := by
    rw [A_succ]
    exact x.bounds.2.1.trans (by gcongr)
  have f := (A_mono ml).trans hl
  have n := large3.trans (A_mono (hm.trans (Nat.le_succ m)))
  have g := len_mono x.pos bound
  rw [len_mul (by norm_num) (by positivity),len_nat] at g
  have h : len 24 ≤ 23 := by
    norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)]
  linarith [log_mono (lt_of_lt_of_le (by decide : 0 < 1000000000) n) f]

theorem P_pos : 0 < P X ↔ 0 < p X := by unfold P; norm_cast

/-- A one-4 value lies in the cone centered on R = 4 P. -/
theorem cone (h : Table.Digit X) : |R X - 4*P X| ≤ 3*P X := by
  obtain ⟨_,u,v⟩ := level_bounds h.2
  rw [abs_le]
  constructor <;> linarith

def Width (X : ℚ) : Prop := |R X - 4*P X| ≤ 9*|P X|

/-- All orientations and all exponents enter through one projection.
If the inner point has bounded width, the outer index must be large
and its log is determined to within a fixed cost per valuation. -/
theorem Aim.project (t : Aim L T) (hz : Table.Digit Z) (z : Entry m Z)
    {i c : ℝ} (dp : 0 < c) (w : Width X) (f : i*P X = c*P Z)
    (g : |i*R X-c*R Z| = c*R T) (h : |i*len X-c*len Z| = c*len T) :
    0 < p Z ∧ L ≤ m ∧ i*R X ≠ c*R Z ∧ |i*len X-c*len Z| ≤ 84*c*P Z := by
  have n : i*R X ≠ c*R Z := sub_ne_zero.mp (abs_pos.mp
    (g.symm ▸ mul_pos dp (show 0 < R T by linarith [t.size.1,t.size.2])))
  have v : |c*R Z - 4*(c*P Z)| ≤ 3*(c*P Z) := by
    rw [mul_left_comm 4,← mul_sub,abs_mul,abs_of_pos dp,mul_left_comm 3]
    exact mul_le_mul_of_nonneg_left (cone hz) dp.le
  obtain ⟨pos,r,_,lim⟩ := Geometry.bound f
    (mul_nonneg dp.le (level_bounds hz.2).1) w v n (x:=len X) (y:=c*len Z) (e:=0)
    (by linarith [mul_le_mul_of_nonneg_left t.loghi dp.le])
  have pz := P_pos.mp (pos_of_mul_pos_right pos dp.le)
  refine ⟨pz,?_,n,by linarith⟩
  have q : R T ≤ 12 * P Z := by apply le_of_mul_le_mul_left _ dp; linarith
  exact_mod_cast (show (L:ℝ) ≤ m by linarith [t.size.1,t.size.2,index_le z hz pz])

/-- Addition of valuation vectors preserves the width 3. Subtraction
enlarges it by at most a factor of three by sparsity of the levels. -/
theorem width_pair (hx : Table.Digit X) (hy : Table.Digit Y) (nx : 0 < X) (ny : 0 < Y)
    (e : B = X*Y ∨ B = X/Y) : Width B := by
  unfold Width
  obtain ⟨px,lx,ux⟩ := level_bounds hx.2
  obtain ⟨py,ly,uy⟩ := level_bounds hy.2
  rcases e with rfl|rfl
  · rw [P_mul nx ny,R_mul nx ny,abs_of_nonneg (add_nonneg px py),abs_le]
    constructor <;> linarith
  rw [P_div nx ny,R_div nx ny,abs_le]
  have gap {X Y : ℚ} (x : Table.Digit X) (y : Table.Digit Y) (h : P X < P Y) :
      2*P X < P Y := by
    unfold P at *
    exact_mod_cast (level x.2).sparse (level y.2) (by exact_mod_cast h)
  rcases lt_trichotomy (P X) (P Y) with h|h|h
  · rw [abs_of_neg (sub_neg.mpr h)]
    constructor <;> linarith [gap hx hy h]
  · have eq := (level hx.2).unique (level hy.2) (by unfold P at h; exact_mod_cast h)
    simp [R,eq,h]
  · rw [abs_of_pos (sub_pos.mpr h)]
    constructor <;> linarith [gap hy hx h]

theorem forbid_direction (t : Aim L T) (hz : Table.Digit Z) (nz : 0 < Z)
    (hx : Table.Digit X) (nx : 0 < X) {j : ℝ} (f : j * P X = P Z)
    (g : |j * R X - R Z| = R T) (h : |j * len X - len Z| = len T) : False := by
  obtain ⟨m,z⟩ := entry hz nz
  have x0 := (level_bounds hx.2).1
  have w : Width X := by
    unfold Width; rw [abs_of_nonneg x0]; linarith [cone hx]
  obtain ⟨pos,lm,n,dist⟩ := t.project hz z zero_lt_one w (i:=j)
    (by simpa) (by simpa) (by simpa)
  rw [one_mul] at n
  rw [one_mul,mul_one] at dist
  have pz := P_pos.mpr pos
  have px := x0.lt_of_ne (right_ne_zero_of_mul (f.trans_ne pz.ne')).symm
  have ne : p X ≠ p Z := by
    intro ep
    have pe : P X = P Z := by rw [P,P,ep]
    have re : R X = R Z := by rw [R,R,(level hx.2).unique (level hz.2) ep]
    have je := mul_right_cancel₀ px.ne' (show j * P X = 1 * P X by linarith)
    exact n (by rw [je,one_mul,re])
  have close : |rho X-rho Z| ≤ 84 := by
    apply le_of_mul_le_mul_left _ pz
    unfold rho
    rw [← abs_of_pos pz,← abs_mul,abs_of_pos pz,Geometry.project f pz,mul_comm (P Z)]
    exact dist
  obtain ⟨a,x⟩ := entry hx nx
  have hm := t.large.trans lm
  have am := (A_mono (by decide : 4 ≤ 6)).trans hm
  obtain ⟨s,u⟩ := abs_le.mp close
  have ha : A 4 ≤ a := by
    by_contra! lt
    have hi := log_minor (by decide : 3 ≤ 4) (by decide) t.large x lt.le
    have l := rho_low z ((A_mono (by decide : 3 ≤ 6)).trans hm) hz (P_pos.mp pz)
    have ll := log_large ((A_mono (by decide : 3 ≤ 6)).trans t.large)
    have y : rho X ≤ log L + 24 := by
      unfold rho
      rw [div_le_iff₀ px]
      nlinarith [P_ge (P_pos.mp px)]
    linarith [log_mono (lt_of_lt_of_le (by decide) t.vast) lm]
  exact far x z ha am hx hz (P_pos.mp px) (P_pos.mp pz) ne (by linarith) (by linarith)

theorem no_linear (t : Aim L T) (hz : Table.Digit Z) (nz : 0 < Z) (nb : 0 < B)
    (e : Table.Scale T Z B) (hx : Table.Digit X) (nx : 0 < X)
    {j : ℝ} (p : P B = j * P X) (r : R B = j * R X) (h : |len B - j * len X| = 0) : False := by
  obtain ⟨i,u,f,g,k⟩ := t.bridge nz nb e
  rw [p,← mul_assoc] at f
  rw [r,← mul_assoc] at g
  apply forbid_direction t hz nz hx nx f g
  rw [abs_eq_zero,sub_eq_zero] at h
  rwa [mul_assoc,← h]

theorem no_power (t : Aim L T) (hz : Table.Digit Z) (nz : 0 < Z) (nb : 0 < B)
    (e : Table.Scale T Z B) (hx : Table.Digit X) (nx : 0 < X) (g : Table.Power B X) : False := by
  obtain ⟨j,m,hm,eq⟩ := g
  have mp : (m:ℝ) ≠ 0 := by positivity
  apply no_linear t hz nz nb e hx nx (j := (j:ℝ)/m)
  · rw [div_mul_eq_mul_div,eq_div_iff mp,mul_comm,← P_pow,eq]
    unfold P p
    rw [padicValRat.zpow,Int.cast_mul]
  · rw [div_mul_eq_mul_div,eq_div_iff mp,mul_comm,← R_pow,eq]
    unfold R r
    rw [padicValRat.zpow,Int.cast_mul]
  · have f := congrArg len eq
    rw [len_pow,len_zpow] at f
    rw [div_mul_eq_mul_div,← f,mul_div_cancel_left₀ _ mp,sub_self,abs_zero]

end
end ThreeFours.QDomain.Growth

/-! ## The geometric estimate for products and quotients -/

namespace ThreeFours.QDomain.Growth
open Real Cancel
set_option maxHeartbeats 1500000
noncomputable section
variable {L a b m d : ℕ} {T Z B X Y : ℚ} {v w i : ℝ}

theorem W_big {a : ℕ} (h : A 3 ≤ a) : 1000000*(a:ℝ) ≤ W a :=
  mul_comm (1000000:ℝ) (a:ℝ) ▸ mul_le_mul_of_nonneg_left (log_large h)
    (Nat.cast_nonneg (α:=ℝ) a)

theorem large_W {a : ℕ} (h : A 3 ≤ a) : 1000000000 ≤ W a := by
  have f : (1000000000:ℝ) ≤ a := by exact_mod_cast large3.trans h
  linarith [W_big h]

theorem W_mono {a b : ℕ} (h : a ≤ b) : W a ≤ W b := by
  rcases Nat.eq_zero_or_pos a with rfl|p
  · rcases Nat.eq_zero_or_pos b with rfl|q
    · exact le_rfl
    simp [W]; exact mul_nonneg (by positivity) (log_nat q)
  exact mul_le_mul (by exact_mod_cast h) (log_mono p h) (log_nat p) (by positivity)

theorem W_scaled {a b : ℕ} {c : ℝ} (h : a ≤ b) (p : 0 < b) (u : (a:ℝ) ≤ c*b) :
    W a ≤ c*W b := by
  rcases Nat.eq_zero_or_pos a with rfl|q
  · rw [W,W,← mul_assoc, Nat.cast_zero,zero_mul]
    exact mul_nonneg (by simpa using u) (log_nat p)
  unfold W
  rw [← mul_assoc]
  exact mul_le_mul u (log_mono q h) (log_nat q) ((Nat.cast_nonneg _).trans u)

theorem W_pair (ha : A 3 ≤ a) (h : Paired a b) :
    0.359*W a ≤ W b ∧ W b ≤ 0.38*W a := by
  have big := large3.trans ha
  have lg := log_large ha
  have q := h.bounds
  have lb : 36*(a:ℝ) ≤ 100*b := by exact_mod_cast q.1
  have ub : 100*(b:ℝ) ≤ 38*a := by exact_mod_cast q.2
  have bp : 0 < b := by omega
  have l := log_mono (by omega : 0 < a) (by omega : a ≤ 3*b)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at l
  norm_num at l
  have L : 0.999 * log a ≤ log b := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  refine ⟨?_,W_scaled (by omega) (by omega) (by linarith)⟩
  have e := mul_le_mul lb L (by linarith) (by positivity)
  unfold W
  linarith [show 0 ≤ (a:ℝ)*log a from mul_nonneg (by positivity) (by linarith)]

structure Fit (m d : ℕ) (v : ℝ) : Prop where
  small : 0.999 * d * W m ≤ v
  big : v ≤ 1.001 * d * W m

theorem near {v : ℝ} (z : Entry m Z) (hm : A 3 ≤ m) (g : P Z ≤ m)
    (h : |v - d * len Z| ≤ 84 * (d:ℝ) * P Z) : Fit m d v := by
  have w := W_big hm
  obtain ⟨l,u⟩ := precise z hm
  obtain ⟨r,s⟩ := abs_le.mp h
  have f (x y : ℝ) (h : x ≤ y) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d)
  constructor
  · linarith [f (0.999*W m+84*P Z) (len Z) (by linarith [Nat.cast_nonneg (α:=ℝ) m])]
  · linarith [f (len Z+84*P Z) (1.001*W m) (by linarith [Nat.cast_nonneg (α:=ℝ) m])]

theorem measure (t : Aim L T) (hz : Table.Digit Z) (nz : 0 < Z) (nb : 0 < B)
    (scale : Table.Scale T Z B) (hd : 0 < d) (w : Width (B^d)) (z : Entry m Z) :
    ∃ i : ℝ, (i=1 ∨ i= -1) ∧ 0 < p Z ∧ A 6 ≤ m ∧
      i * P (B^d) = d * P Z ∧ i*R (B^d) ≠ d*R Z ∧
      |i*len (B^d) - d * len Z| ≤ 84 * (d:ℝ) * P Z ∧ Fit m d (i*len (B^d)) := by
  obtain ⟨i,u,f,g,k⟩ := t.bridge nz nb scale
  have dp : 0 < (d:ℝ) := by positivity
  have F : i * P (B^d) = d * P Z := by rw [P_pow,mul_left_comm,f]
  have G : |i*R (B^d) - d*R Z| = d*R T := by
    rw [R_pow,mul_left_comm,← mul_sub,abs_mul,abs_of_pos dp,g]
  have H : |i*len (B^d) - d*len Z| = d*len T := by
    rw [len_pow,mul_left_comm,← mul_sub,abs_mul,abs_of_pos dp,k]
  obtain ⟨pz,lm,n,dist⟩ := t.project hz z dp w F G H
  have ht := t.large.trans lm
  exact ⟨i,u,pz,ht,F,n,dist,near z ((A_mono (by decide : 3 ≤ 6)).trans ht) (index_le z hz pz) dist⟩

end
end ThreeFours.QDomain.Growth

/-! The three possible size relationships between the two inner inputs
give four disjoint intervals for their logarithmic sum or difference. -/
namespace ThreeFours.QDomain.Growth
open Real Cancel
set_option maxHeartbeats 1400000
noncomputable section
variable {L a b m d s : ℕ} {T Z B X Y : ℚ} {v : ℝ}

def Bands (a : ℕ) (v : ℝ) : Prop :=
  (0.60*W a ≤ v ∧ v ≤ 0.66*W a) ∨ (0.99*W a ≤ v ∧ v ≤ 1.01*W a) ∨
  (1.34*W a ≤ v ∧ v ≤ 1.39*W a) ∨ (1.99*W a ≤ v ∧ v ≤ 2*W a)

theorem no_adjacent (ha : A 3 ≤ a) (h : Paired a m) (b : Bands a v)
    (f : Fit m (2^s) v) : False := by
  obtain ⟨l,u⟩ := W_pair ha h
  have p := large_W ha
  obtain ⟨r,t⟩ := f
  have g : 0 < W m := by linarith
  by_cases sm : s < 3
  · interval_cases s <;> norm_num at r t <;> rcases b with b|b|b|b <;> linarith
  have e : (8:ℝ) ≤ ↑(2^s:ℕ) := by
    exact_mod_cast (show 2^3 ≤ (2:ℕ)^s from Nat.pow_le_pow_right (by decide) (by omega))
  have w := mul_le_mul_of_nonneg_right e g.le
  rcases b with b|b|b|b <;> linarith

theorem short_len (x : Entry a X) : -45 ≤ len X := by
  have p := len_mono (by norm_num : (0:ℚ)<1) x.bounds.1
  rw [len_mul (by norm_num) x.pos] at p
  norm_num [len] at *
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<45)]

theorem fit_large (hm : A 6 ≤ m) (hd : 1 ≤ d) (f : Fit m d v) :
    10 * log (A 6) ≤ v ∧ 1000000000 ≤ v := by
  have g := (A_mono (by decide : 3 ≤ 6)).trans hm
  have q := large3.trans (A_mono (by decide : 3 ≤ 6))
  have l := log_mono (by omega : 0 < A 6) ((A_mono (by decide : 6 ≤ 6)).trans hm)
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have r : (1000000000:ℝ) ≤ m := by exact_mod_cast large3.trans g
  have u := W_big g
  have s := mul_le_mul_of_nonneg_right dp (show 0 ≤ W m by linarith)
  constructor <;> linarith [f.small,log_le_sub_one_of_pos
    (by have := large3.trans g; positivity : 0 < (m:ℝ))]

theorem force_large (x : Entry a X) (v1 : 10*log (A 6) ≤ v) (v2 : 1000000000 ≤ v)
    (h : v ≤ 2*len X + 45) : A 5 ≤ a := by
  by_contra! e
  have q := len_mono x.pos (x.bounds.2.1.trans
    (show (24:ℚ)*a.factorial ≤ 24*A 6 by rw [A_succ 5]; gcongr))
  have aa : 0 < (A 6:ℚ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 1000000000) (large3.trans (A_mono (by decide : 3 ≤ 6)))
  rw [len_mul (by norm_num) aa,
    len_nat] at q
  have sm : len 24 ≤ 23 := by norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)]
  linarith

def Form (X Y Z : ℚ) (d : ℕ) (v : ℝ) : Prop :=
  (v = len X + len Y ∧ P X + P Y = d*P Z ∧ R X + R Y ≠ d*R Z) ∨
  (v = len X - len Y ∧ P X - P Y = d*P Z)

theorem double (hx : Table.Digit X) (hy : Table.Digit Y) (hz : Table.Digit Z)
    (p : P X + P Y = 2*P Z) : R X + R Y = 2*R Z := by
  have a := level hx.2
  have b := level hy.2
  have c := level hz.2
  unfold P at p
  obtain ⟨l,u⟩ : QDomain.p X = QDomain.p Z ∧ QDomain.p Y = QDomain.p Z := by
    have e : QDomain.p X + QDomain.p Y = 2*QDomain.p Z := by exact_mod_cast p
    have := a.nonneg
    have := b.nonneg
    rcases lt_trichotomy (QDomain.p X) (QDomain.p Z) with h|h|h
    · have := c.sparse b (by omega); omega
    · omega
    · have := c.sparse a h; omega
  unfold R
  rw [a.unique c l,b.unique c u]
  ring

theorem split_inputs (x : Entry a X) (y : Entry b Y) (ha : A 5 ≤ a)
    (ba : b < a) :
    (Paired a b ∧ 0.35*W a ≤ len Y ∧ len Y ≤ 0.38*W a) ∨
    (20*log b ≤ 9*log a ∧ -45 ≤ len Y ∧ len Y ≤ 0.001*W a) := by
  have g := (A_mono (by decide : 3 ≤ 5)).trans ha
  have wa := (x.big (lt_of_lt_of_le (by decide) (large3.trans g))).2.1
  have p := large_W g
  have h : Paired a b ∨ 20*log b ≤ 9*log a := by
    rcases Nat.eq_zero_or_pos b with rfl|pb
    · right; simp; linarith [log_large g]
    exact gap wa (y.big pb).2.1 g ba
  rcases h with q|q
  · left
    have l := W_pair g q
    have hb : A 3 ≤ b := by
      have low := A_mono (by decide : 3+1 ≤ 5)
      have := q.bounds
      have n := large3
      rw [A_succ] at low
      have z := Nat.factorial_le (show 4 ≤ A 3-1 by omega)
      have e : (A 3).factorial = A 3*(A 3-1).factorial := by
        conv => lhs; arg 1; rw [← Nat.sub_add_cancel (by omega : 1 ≤ A 3)]
        rw [Nat.factorial_succ,Nat.sub_add_cancel (by omega)]
      have := Nat.mul_le_mul_left (A 3) (le_trans (by decide : 4 ≤ Nat.factorial 4) z)
      omega
    exact ⟨q,by linarith [(precise y hb).1],(precise y hb).2.trans l.2⟩
  · right
    exact ⟨q,short_len y,by linarith [tiny_W g ba q,(log_entry y).2,W_big g]⟩

theorem bands (x : Entry a X) (y : Entry b Y) (ha : A 5 ≤ a) (ba : b ≤ a)
    (f : Form X Y Z d v) (big : 1000000000 ≤ v) : Bands a v := by
  have g := (A_mono (by decide : 3 ≤ 5)).trans ha
  have p := large_W g
  have l := precise x g
  rcases ba.eq_or_lt with rfl|lt
  · have h := precise y g
    rcases f with ⟨e,_⟩|⟨e,_⟩
    · exact .inr (.inr (.inr ⟨by linarith,by linarith⟩))
    · have q := len_mono x.pos ((x.big (by have := large3.trans g; omega)).2.2.2.2.trans
        (y.big (by have := large3.trans g; omega)).2.2.2.1)
      rw [len_mul (by norm_num) y.pos] at q
      have u : len 3 ≤ 2 := by norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
      linarith
  rcases split_inputs x y ha lt with ⟨_,u,w⟩|⟨_,u,w⟩
  · rcases f with ⟨e,_⟩|⟨e,_⟩
    · exact .inr (.inr (.inl ⟨by linarith,by linarith⟩))
    · exact .inl ⟨by linarith,by linarith⟩
  · right; left
    rcases f with ⟨e,_⟩|⟨e,_⟩ <;> constructor <;> linarith

end
end ThreeFours.QDomain.Growth

namespace ThreeFours.QDomain.Growth
open Real Cancel
set_option maxHeartbeats 1500000
noncomputable section
variable {a b m d : ℕ} {Z X Y : ℚ} {v : ℝ}

theorem sizeP (x : Entry a X) (hx : Table.Digit X) (ha : A 3 ≤ a) :
    198*P X ≤ a ∧ (P X ≤ log a ∨ (a:ℝ) ≤ 200*P X) := by
  have l := large3.trans ha
  have u := log_large ha
  have n : (1000000000:ℝ) ≤ a := by exact_mod_cast l
  rcases (x.big (by omega)).2.2.1 with rfl|rfl
  · rw [factP]
    have := f199_bounds a
    refine ⟨?_,.inr ?_⟩
    · exact_mod_cast (show 198*f199 a ≤ a by omega)
    · exact_mod_cast (show a ≤ 200*f199 a by omega)
  · have t : P (numDerangements a) ≤ log a := by
      by_cases h : 0 < p (numDerangements a)
      · linarith [(by_der hx h).2]
      rw [← P_pos] at h; linarith
    exact ⟨by nlinarith [log_sq ha],.inl t⟩

theorem small_P (y : Entry b Y) (hy : Table.Digit Y) : P Y ≤ b := by
  by_cases h : 0 < p Y
  · exact index_le y hy h
  rw [← P_pos] at h
  linarith [Nat.cast_nonneg (α:=ℝ) b]

theorem tiny_square (g : A 3 ≤ a) (h : 20*log b ≤ 9*log a) :
    1000000 * (b:ℝ)^2 ≤ a := by
  have f := tiny g h
  linarith [mul_le_mul_of_nonneg_left (show 1 ≤ log a by linarith [log_large g])
    (sq_nonneg (b:ℝ))]

theorem y_bounds (x : Entry a X) (y : Entry b Y) (hy : Table.Digit Y)
    (ha : A 5 ≤ a) (ba : b ≤ a) :
    (198*P Y ≤ a ∧ (b < a → 400*P Y ≤ a)) ∧
    ((a:ℝ) ≤ 600*P Y ∨ 1000000*(P Y)^2 ≤ a) := by
  have h := (A_mono (by decide : 3 ≤ 5)).trans ha
  have big := large3.trans h
  have qa : (1000000000:ℝ) ≤ a := by exact_mod_cast big
  have f : (36:ℝ)*a ≤ 100*b ∧ (b < a → 100*(b:ℝ) ≤ 38*a) ∨
      20*log b ≤ 9*log a := by
    rcases ba.eq_or_lt with rfl|lt
    · exact .inl ⟨by linarith,by omega⟩
    rcases split_inputs x y ha lt with ⟨g,_⟩|⟨g,_⟩
    · exact .inl ⟨by exact_mod_cast g.bounds.1,fun _ => by exact_mod_cast g.bounds.2⟩
    exact .inr g
  have ny := (level_bounds hy.2).1
  rcases f with ⟨lo,up⟩|q
  · have hb : A 3 ≤ b := by
      have g : 36*a ≤ 100*b := by exact_mod_cast lo
      have l := (A_mono (by decide : 3+1 ≤ 5)).trans ha
      rw [A_succ] at l
      have e : (A 3).factorial = A 3*(A 3-1).factorial := by
        conv => lhs; arg 1; rw [← Nat.sub_add_cancel (by have := large3; omega : 1 ≤ A 3)]
        rw [Nat.factorial_succ,Nat.sub_add_cancel (by have := large3; omega)]
      have z := Nat.factorial_le (show 4 ≤ A 3-1 by have := large3; omega)
      have := Nat.mul_le_mul_left (A 3) (le_trans (by decide : 4 ≤ Nat.factorial 4) z)
      omega
    obtain ⟨u,v⟩ := sizeP y hy hb
    refine ⟨⟨by linarith [show (b:ℝ) ≤ a by exact_mod_cast ba],fun lt => by linarith [up lt]⟩,?_⟩
    rcases v with v|v
    · right
      have t := log_mono (lt_of_lt_of_le (by decide) (large3.trans hb)) ba
      nlinarith [log_sq h]
    left; linarith
  have r := tiny_square h q
  have t := small_P y hy
  exact ⟨⟨by nlinarith,fun _ => by nlinarith⟩,.inr (by nlinarith)⟩

theorem low_product (h : A 3 ≤ a) (hm : A 3 ≤ m) (ma : m < a)
    (low : 0.6*W a ≤ v)
    (fit : Fit m d v) : 0.25*(a:ℝ) ≤ (d:ℝ)*m := by
  have l := log_large h
  have g : (m:ℝ)*log m ≤ m * log a :=
    mul_le_mul_of_nonneg_left (log_mono (lt_of_lt_of_le (by decide) (large3.trans hm)) ma.le)
      (Nat.cast_nonneg m)
  have f := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) d)
  have r := fit.big
  unfold W at r low
  apply le_of_mul_le_mul_right _ (show 0 < log a by linarith)
  linarith [large_W h,show 0 ≤ (a:ℝ)*log a from mul_nonneg (by positivity) (by linarith)]

theorem spread (x : Entry a X) (y : Entry b Y) (hx : Table.Digit X) (hy : Table.Digit Y)
    (ha : A 5 ≤ a) (ba : b ≤ a) (hm : A 3 ≤ m) (ma : m < a)
    (sep : 20*log m ≤ 9*log a) (hd : 1 ≤ d) (pz : 0 < p Z)
    (fit : Fit m d v) (form : Form X Y Z d v) (band : Bands a v) :
    100 * (d*P Z) * log a ≤ v ∧ v ≤ 1500 * (d*P Z) * log a := by
  have h := (A_mono (by decide : 3 ≤ 5)).trans ha
  have l := log_large h
  have w := large_W h
  have la := W_big h
  have qa : (1000000000:ℝ) ≤ a := by exact_mod_cast large3.trans h
  have low : 0.6*W a ≤ v := by rcases band with t|t|t|t <;> linarith
  have hi : v ≤ 2*W a := by rcases band with t|t|t|t <;> linarith
  have ⟨px,altx⟩ := sizeP x hx h
  have ⟨⟨py,py'⟩,alty⟩ := y_bounds x y hy ha ba
  have nx := (level_bounds hx.2).1
  have ny := (level_bounds hy.2).1
  have pos : (d:ℝ) ≤ d*P Z := le_mul_of_one_le_right (by positivity) (P_ge pz)
  constructor
  · have aux {c : ℝ} (f : 100*(d*P Z) ≤ c*a) : 100 * (d*P Z) * log a ≤ c*W a := by
      rw [W,← mul_assoc c]
      exact mul_le_mul_of_nonneg_right f (by linarith)
    rcases form with ⟨e,q,_⟩|⟨_,q⟩
    · rcases ba.eq_or_lt with rfl|lt
      · exact le_trans (aux (c:=1.5) (by linarith)) (by linarith [(precise x h).1,(precise y h).1])
      exact le_trans (aux (c:=0.9) (by linarith [py' lt]))
        (by linarith [(precise x h).1,short_len y])
    exact (aux (by linarith : 100*(d*P Z) ≤ 0.6*a)).trans low
  · suffices g : (a:ℝ) ≤ 700*(d*P Z) by
      have e := mul_le_mul_of_nonneg_right g (show 0 ≤ log a by linarith)
      unfold W at hi
      linarith [show 0 ≤ (a:ℝ)*log a from mul_nonneg (by positivity) (by linarith)]
    rcases altx with q|q
    · rcases alty with u|u
      · rcases form with ⟨_,f,_⟩|⟨_,f⟩ <;> linarith [show (1:ℝ) ≤ d by exact_mod_cast hd,
          show 1000*log a ≤ a by nlinarith [log_sq h]]
      have g := low_product h hm ma low fit
      have r := tiny_square h sep
      have c : (d:ℝ) ≤ log a + P Y := by rcases form with ⟨_,f,_⟩|⟨_,f⟩ <;> linarith
      have t := mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) m)
      linarith [log_sq h,sq_nonneg (log a - (m:ℝ)),sq_nonneg (P Y - (m:ℝ))]
    rcases form with ⟨_,f,_⟩|⟨e,f⟩
    · linarith
    rcases ba.eq_or_lt with rfl|lt
    · have hq := len_mono x.pos ((x.big (by have := large3.trans h; omega)).2.2.2.2.trans
        (y.big (by have := large3.trans h; omega)).2.2.2.1)
      rw [len_mul (by norm_num) y.pos] at hq
      have u : len 3 ≤ 2 := by norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
      linarith
    linarith [py' lt]

end
end ThreeFours.QDomain.Growth

namespace ThreeFours.QDomain.Growth
open Real Cancel
set_option maxHeartbeats 1600000
noncomputable section
variable {L a b m d s : ℕ} {T Z B X Y : ℚ} {v i : ℝ}

/-- Projection to a single slope is enough once the inputs are separated. -/
theorem off_band (wa : Writes 1 a) (ha : A 5 ≤ a) (z : Entry m Z)
    (hz : Table.Digit Z) (pz : 0 < p Z) (hm : A 3 ≤ m)
    (sep : 20*log m ≤ 9*log a) (hd : 1 ≤ d)
    (dist : |v - d * len Z| ≤ 84 * (d:ℝ) * P Z)
    (lo : 100 * (d*P Z) * log a ≤ v) (up : v ≤ 1500 * (d*P Z) * log a) : False := by
  have pos := P_pos.mpr pz
  have dp : 0 < (d:ℝ) := by positivity
  have q : (d*P Z)*rho Z = d*len Z := by
    rw [rho,mul_assoc,mul_div_cancel₀ _ pos.ne']
  have ll := abs_le.mp dist
  have low : 100*log a ≤ rho Z+84 := by
    apply le_of_mul_le_mul_left _ (mul_pos dp pos)
    linarith
  have hi : rho Z ≤ 1500*log a + 84 := by
    apply le_of_mul_le_mul_left _ (mul_pos dp pos)
    linarith
  have big := log_large ((A_mono (by decide : 3 ≤ 5)).trans ha)
  have f := large3.trans hm
  rcases (z.big (by omega)).2.2.1 with rfl|rfl
  · linarith [(fact_rho hm).2]
  rcases mixed wa ((A_mono (by decide : 4 ≤ 5)).trans ha) hm z hz pz with h|h <;> linarith

theorem ordered (x : Entry a X) (y : Entry b Y) (z : Entry m Z)
    (hx : Table.Digit X) (hy : Table.Digit Y) (hz : Table.Digit Z) (pz : 0 < p Z)
    (ord : Y ≤ X) (hm : A 6 ≤ m) (hd : 2 ≤ d) (dy : d = 2^s)
    (form : Form X Y Z d v) (fit : Fit m d v)
    (dist : |v - d * len Z| ≤ 84 * (d:ℝ) * P Z) : False := by
  have f := fit_large hm (by omega) fit
  have h := len_mono y.pos ord
  have ha := force_large x f.1 f.2 (by
    rcases form with ⟨eq,_⟩|⟨eq,_⟩ <;> linarith [short_len y,short_len x])
  have g := (A_mono (by decide : 3 ≤ 5)).trans ha
  have h3 := (A_mono (by decide : 3 ≤ 6)).trans hm
  have wa := (x.big (lt_of_lt_of_le (by decide) (large3.trans g))).2.1
  have wm := (z.big (lt_of_lt_of_le (by decide) (large3.trans h3))).2.1
  have ba := x.index_le y ord
  have band := bands x y ha ba form f.2
  have ma : m < a := by
    by_contra! hle
    have q := (precise x g).2.trans (W_mono hle)
    have l := large_W h3
    have low := fit.small
    rcases form with ⟨e,u,n⟩|⟨e,u⟩
    · by_cases eq : d=2
      · rw [eq,Nat.cast_ofNat] at u n
        exact n (double hx hy hz u)
      have t := mul_le_mul_of_nonneg_right
        (show (3:ℝ) ≤ d by exact_mod_cast (show 3 ≤ d by omega)) (show 0 ≤ W m by linarith)
      linarith
    have t := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ d by exact_mod_cast hd) (show 0 ≤ W m by linarith)
    linarith [short_len y]
  rcases gap wa wm g ma with pair|sep
  · subst d; exact no_adjacent g pair band fit
  obtain ⟨lo,up⟩ := spread x y hx hy ha ba h3 ma sep (by omega) pz fit form band
  exact off_band wa ha z hz pz h3 sep (by omega) dist lo up

private theorem first_depth (hx : Table.Digit X) (hy : Table.Digit Y) (hz : Table.Digit Z)
    (nx : 0 < X) (ny : 0 < Y) {i : ℝ} (u : i=1 ∨ i= -1)
    (e : B=X*Y ∨ B=X/Y) (f : i*P B = P Z) (n : i*R B ≠ R Z) : False := by
  have x := level hx.2
  have y := level hy.2
  have z := level hz.2
  have bar {X Y Z : ℚ} (a : Level (p X) (r X)) (b : Level (p Y) (r Y))
      (c : Level (p Z) (r Z)) (h : P X + P Y = P Z) : R X + R Y = R Z := by
    unfold R
    exact_mod_cast a.split b c (by unfold P at h; exact_mod_cast h)
  apply n
  rcases e with rfl|rfl
  · rw [P_mul nx ny] at f
    rw [R_mul nx ny]
    rcases u with rfl|rfl
    · simpa using bar x y z (by linarith)
    have nn := (level_bounds hx.2).1
    have mm := (level_bounds hy.2).1
    have zz := (level_bounds hz.2).1
    linarith [(level_bounds hx.2).2.1,(level_bounds hx.2).2.2,(level_bounds hy.2).2.1,
      (level_bounds hy.2).2.2,(level_bounds hz.2).2.1,(level_bounds hz.2).2.2]
  rw [P_div nx ny] at f
  rw [R_div nx ny]
  rcases u with rfl|rfl
  · linarith [bar y z x (by linarith)]
  linarith [bar x z y (by linarith)]

theorem no_pair (t : Aim L T) (hz : Table.Digit Z) (nz : 0 < Z) (nb : 0 < B)
    (scale : Table.Scale T Z B)
    (hx : Table.Digit X) (hy : Table.Digit Y) (nx : 0 < X) (ny : 0 < Y)
    (e : B^(2^s:ℕ) = X*Y ∨ B^(2^s:ℕ) = X/Y) : False := by
  obtain ⟨a,x⟩ := entry hx nx
  obtain ⟨b,y⟩ := entry hy ny
  obtain ⟨m,z⟩ := entry hz nz
  obtain ⟨i,u,pz,hm,F,rn,dist,fit⟩ :=
    measure t hz nz nb scale (by positivity) (width_pair hx hy nx ny e) z
  have hd : 2 ≤ 2^s := by
    cases s with
    | zero =>
      simp only [pow_zero,pow_one,Nat.cast_one,one_mul] at e F rn
      exact (first_depth hx hy hz nx ny u e F rn).elim
    | succ k => exact Nat.le_self_pow (by omega) _
  have big := (fit_large hm (by omega) fit).2
  rcases e with e|e
  · rw [e,len_mul nx ny] at big
    rw [e,P_mul nx ny] at F
    rw [e,R_mul nx ny] at rn
    rcases u with rfl|rfl
    · rw [one_mul] at rn F
      rcases le_total Y X with lt|lt
      · exact ordered x y z hx hy hz pz lt hm hd rfl
          (.inl ⟨by rw [e,len_mul nx ny,one_mul],F,rn⟩) fit dist
      rw [add_comm] at F rn
      exact ordered y x z hy hx hz pz lt hm hd rfl
        (.inl ⟨by rw [e,len_mul nx ny,one_mul,add_comm],F,rn⟩) fit dist
    linarith [short_len x,short_len y]
  rw [e,len_div nx ny] at big
  rw [e,P_div nx ny] at F
  rcases u with rfl|rfl
  · have lt : Y ≤ X := by by_contra! h; linarith [len_mono x.pos h.le]
    exact ordered x y z hx hy hz pz lt hm hd rfl
      (.inr ⟨by rw [e,len_div nx ny,one_mul],by linarith⟩) fit dist
  have lt : X ≤ Y := by by_contra! h; linarith [len_mono y.pos h.le]
  exact ordered y x z hy hx hz pz lt hm hd rfl
    (.inr ⟨by rw [e,len_div nx ny]; ring,by linarith⟩) fit dist

end
end ThreeFours.QDomain.Growth

/-! ## Cancellation in an inner sum or difference -/

/-! Equality at the prime 2 and a high prime singles out the seed
and then the number of pairs of derangements. -/
namespace ThreeFours.QDomain.Growth
open Nat Cancel Checks
noncomputable section
set_option maxHeartbeats 1200000
local notation "D" => numDerangements
local instance ties199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance ties59 : Fact (Nat.Prime 59) := ⟨by decide⟩
variable {X Y Q : ℚ} {a b k : ℕ}

theorem tie (hx : Table.Digit X) (hy : Table.Digit Y) (hp : 0 < p X)
    (eq : p X = p Y) (ev : V X = V Y) : X = Y := by
  obtain ⟨a,i,j,ha,ex,ey⟩ := HSet.same_orbit hx hy (by omega) eq
  unfold V at ev
  rw [ex,ey,padicValRat.of_nat,padicValRat.of_nat] at ev
  have ij := (hop_strict ha).injective (a₁:=i) (a₂:=j) (by
    simp only [Int.cast_natCast,Nat.cast_inj] at ev
    exact ev)
  rw [ex,ij,ey]

theorem add_high (hx : Table.Digit X) (hy : Table.Digit Y) (x : Entry a X) (y : Entry b Y)
    (v : 4 ≤ V (X+Y)) (u : 0 < P (X+Y) ∨ 0 < R (X+Y)) : 0 < p X := by
  obtain ⟨n,en⟩ := x.scaled
  obtain ⟨m,em⟩ := y.scaled
  have sn : 45*(X+Y) = ((n+m:ℕ):ℚ) := by rw [mul_add,en,em,Nat.cast_add]
  have sp := add_pos x.pos y.pos
  unfold V at v
  rw [scaled_val sn sp (.inl rfl)] at v
  have bits : 16 ∣ n+m := by
    have l : 4 ≤ padicValNat 2 (n+m) := by exact_mod_cast v
    exact (show 16 = 2^4 by decide) ▸ (pow_dvd_pow 2 l).trans pow_padicValNat_dvd
  apply cancel_high hx hy en em x.pos bits
  rcases u with h|h
  · unfold P p at h
    rw [scaled_val sn sp (.inr (.inr rfl))] at h
    have pos : 0 < padicValNat 199 (n+m) := by exact_mod_cast h
    exact .inl (padicValNat.dvd_of_ne_zero pos.ne')
  · unfold R r at h
    rw [scaled_val sn sp (.inr (.inl rfl))] at h
    have pos : 0 < padicValNat 59 (n+m) := by exact_mod_cast h
    exact .inr (padicValNat.dvd_of_ne_zero pos.ne')

end
end ThreeFours.QDomain.Growth

namespace ThreeFours.QDomain.Growth
open Cancel Real
noncomputable section
set_option maxHeartbeats 1300000
local notation "D" => numDerangements
local instance both199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance both59 : Fact (Nat.Prime 59) := ⟨by decide⟩
variable {X Y Q : ℚ} {a b : ℕ} {u : ℝ}

def Both (u : ℝ) (Q : ℚ) : Prop :=
  u ≤ V Q ∧ (u ≤ P Q ∨ u ≤ R Q)

def Seen (u : ℝ) (X : ℚ) : Prop := u ≤ V X ∨ u ≤ R X

def Cap (a : ℕ) (u : ℝ) (Q : ℚ) : Prop :=
  u ≤ 2*a ∧ (IsSquare Q → 1000*u^2 ≤ a)

theorem log_cap (h : A 3 ≤ a) (hu : 4 ≤ u) (lo : u ≤ 3 * log a) : Cap a u Q := by
  have t := log_sq h
  have l := log_large h
  constructor
  · nlinarith
  · intro; nlinarith

theorem seen_bounds (x : Entry b X) (ha : A 3 ≤ a) (ba : b ≤ a)
    (hu : 4 ≤ u) (s : Seen u X) :
    u ≤ (b:ℝ) + 1080 ∧ (u ≤ 3 * log a ∨ X = b.factorial) := by
  have l : V X ≤ (b:ℝ) + 1080 := by unfold V; exact_mod_cast (x.val (p:=2) (.inl rfl)).2
  have r : R X ≤ (b:ℝ) + 1080 := by unfold R QDomain.r; exact_mod_cast (x.val (p:=59) (.inr rfl)).2
  have bd : u ≤ (b:ℝ)+1080 := by rcases s with s|s <;> linarith
  refine ⟨bd,?_⟩
  rcases Nat.eq_zero_or_pos b with rfl|bp
  · left; norm_num at bd; linarith [log_large ha]
  obtain ⟨lb,_,g,_,_⟩ := x.big bp
  rcases g with g|rfl
  · exact .inr g
  left
  have t := log_mono bp ba
  have aux {p v : ℕ} (p2 : 2 ≤ p) (e : p^v ≤ b) : (v:ℝ) ≤ 3*log a := by
    have q := log_mono (by positivity) ((Nat.pow_le_pow_left p2 v).trans e)
    rw [Nat.cast_pow,log_pow] at q
    norm_num at q
    nlinarith [log_two.1,Nat.cast_nonneg (α:=ℝ) v]
  rcases s with s|s
  · unfold V at s
    rw [padicValRat.of_nat,Int.cast_natCast] at s
    exact s.trans (aux le_rfl (der_2 lb))
  unfold R QDomain.r at s
  rw [padicValRat.of_nat,Int.cast_natCast] at s
  have hp : 0 < padicValNat 59 (D b) := by
    exact_mod_cast (show (0:ℝ) < padicValNat 59 (D b) by linarith)
  have nz : D b ≠ 0 := by intro e; rw [e] at hp; simp at hp
  exact s.trans (aux (by decide : 2 ≤ 59) (Der.bound nz hp))

theorem different {q : ℕ} [Fact q.Prime] (x : 0 < X) (y : 0 < Y) (h : 0 < Q)
    (eq : Q=X+Y ∨ Q=X-Y) (v : padicValRat q X ≠ padicValRat q Y) :
    padicValRat q Q = min (padicValRat q X) (padicValRat q Y) := by
  rcases eq with rfl|rfl
  · exact padicValRat.add_eq_min h.ne' x.ne' y.ne' v
  rw [sub_eq_add_neg] at h ⊢
  rw [padicValRat.add_eq_min h.ne' x.ne' (neg_ne_zero.mpr y.ne')
    (by rwa [padicValRat.neg] : padicValRat q X ≠ padicValRat q (-Y)),padicValRat.neg]

/-- The same prime of multiplicity one remains visible after adding
or subtracting the smaller factorial from the larger. -/
theorem factorial_pair (hb : 2 ≤ b) (h : 2*b ≤ a) (pos : 0 < Q)
    (e : Q=(a.factorial:ℚ)+b.factorial ∨ Q=(a.factorial:ℚ)-b.factorial) : ¬ IsSquare Q := by
  obtain ⟨p,hp,lo,one⟩ := prime_once hb
  let : Fact p.Prime := ⟨hp⟩
  have v : padicValRat p b.factorial = 1 := by
    rw [padicValRat.of_nat,← Nat.factorization_def _ hp,one]; rfl
  have f : 2 ≤ padicValNat p a.factorial := by
    have d : 2 ≤ a/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    rw [← padicValNat_mul_div_factorial a,padicValNat_factorial_mul]; omega
  have big : 1 < padicValRat p a.factorial := by rw [padicValRat.of_nat]; omega
  have g := different (by positivity) (by positivity) pos e (by omega : padicValRat p a.factorial ≠ padicValRat p b.factorial)
  rintro ⟨w,rfl⟩
  rw [← sq,padicValRat.pow,v,min_eq_right big.le] at g
  norm_num at g; omega

theorem seen_cap (x : Entry a X) (y : Entry b Y)
    (ha : A 5 ≤ a) (lt : Y < X) (hu : 4 ≤ u) (pos : 0 < Q) (eq : Q=X+Y ∨ Q=X-Y)
    (sx : Seen u X) (sy : Seen u Y) : Cap a u Q := by
  have g := (A_mono (by decide : 3 ≤ 5)).trans ha
  have big := large3.trans g
  have aa : (1000000000:ℝ) ≤ a := by exact_mod_cast big
  have ba := x.index_le y lt.le
  obtain ⟨l,h|xf⟩ := seen_bounds x g le_rfl hu sx
  · exact log_cap g hu h
  obtain ⟨v,h|yf⟩ := seen_bounds y g ba hu sy
  · exact log_cap g hu h
  refine ⟨by linarith,fun sq => ?_⟩
  have bl : b < a := ba.lt_of_ne (by rintro rfl; rw [xf,yf] at lt; exact lt_irrefl _ lt)
  rw [xf,yf] at eq
  have gap := big_gap (x.big (by omega)).2.1 y (by omega) bl
  by_cases hb : 2 ≤ b
  · exact (factorial_pair hb gap pos eq sq).elim
  have : (b:ℝ) ≤ 1 := by exact_mod_cast (show b ≤ 1 by omega)
  exact (log_cap g hu (by linarith [log_large g])).2 sq

theorem close_log (x : Entry a X) (y : Entry b Y) (lt : Y < X) (ha : A 5 ≤ a)
    (ev : V X = V Y) (er : r X = r Y) :
    V (X-Y) ≤ 3 * log a := by
  obtain ⟨C,rfl,f⟩ := close_bound_explicit
  let k := (padicValRat 2 (X-Y)).toNat
  have d := f (k:=k) x y lt (by unfold V at ev; exact_mod_cast ev) er
  by_cases nz : 0 ≤ padicValRat 2 (X-Y)
  · have c := d (by dsimp [k]; omega)
    have t := closeBound_le
    have l := log_mono (by positivity) (show 2^k ≤ 1082*a by omega)
    have big := (A_mono (by decide : 3 ≤ 5)).trans ha
    have ap := large3.trans big
    rw [Nat.cast_pow,Nat.cast_mul,log_pow,log_mul (by positivity) (by positivity)] at l
    norm_num at l
    have e : V (X-Y) = (k:ℝ) := by unfold V k; rw [← Int.cast_natCast,Int.toNat_of_nonneg nz]
    rw [e]
    nlinarith [log_two.1,Nat.cast_nonneg (α:=ℝ) k,log_large big,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1082)]
  unfold V
  have le : (padicValRat 2 (X-Y):ℝ) < 0 := by exact_mod_cast lt_of_not_ge nz
  linarith [log_large ((A_mono (by decide : 3 ≤ 5)).trans ha)]

theorem cancellation (x : Entry a X) (y : Entry b Y) (hx : Table.Digit X) (hy : Table.Digit Y)
    (ha : A 5 ≤ a) (lt : Y < X) (hu : 4 ≤ u) (eq : Q=X+Y ∨ Q=X-Y)
    (pos : 0 < Q) (h : Both u Q) : Cap a u Q := by
  have cap := seen_cap x y ((A_mono (by decide : 5 ≤ 5)).trans ha) lt hu pos eq
  obtain ⟨v,w⟩ := h
  by_cases ev : V X = V Y
  · by_cases ep : p X = p Y
    · have er := (level hx.2).unique (level hy.2) ep
      rcases eq with rfl|rfl
      · have hp := add_high hx hy x y (hu.trans v) (by
          rcases w with w|w
          · exact .inl (by linarith)
          exact .inr (by linarith))
        exact (lt.ne (tie hx hy hp ep ev).symm).elim
      exact log_cap ((A_mono (by decide : 3 ≤ 5)).trans ha) hu (v.trans (close_log x y lt ha ev er))
    have er : r X ≠ r Y := by
      rcases lt_or_gt_of_ne ep with l|l
      · exact ((level hx.2).strict (level hy.2) l).ne
      exact ((level hy.2).strict (level hx.2) l).ne'
    rcases w with w|w
    · unfold P p at w
      rw [different x.pos y.pos pos eq ep,Int.cast_min] at w
      exact cap (.inr ((le_min_iff.mp w).1.trans (level_bounds hx.2).2.1))
        (.inr ((le_min_iff.mp w).2.trans (level_bounds hy.2).2.1))
    unfold R r at w
    rw [different x.pos y.pos pos eq er,Int.cast_min] at w
    exact cap (.inr (le_min_iff.mp w).1) (.inr (le_min_iff.mp w).2)
  unfold V at v ev
  rw [different x.pos y.pos pos eq (by exact_mod_cast ev : padicValRat 2 X ≠ padicValRat 2 Y),
    Int.cast_min] at v
  exact cap (.inl (le_min_iff.mp v).1) (.inl (le_min_iff.mp v).2)

end
end ThreeFours.QDomain.Growth

namespace ThreeFours.QDomain.Growth
open Cancel Real
noncomputable section
set_option maxHeartbeats 1500000
local instance sl199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance sl59 : Fact (Nat.Prime 59) := ⟨by decide⟩
variable {L a b m d : ℕ} {T Z B X Y Q : ℚ}

theorem amplify {k : ℕ} (h : 3 ≤ k) : 1000000 * A k ≤ A (k+1) := by
  have n := large3.trans (A_mono h)
  have f := Nat.factorial_le (show 10 ≤ A k-1 by omega)
  rw [A_succ]
  conv => rhs; arg 1; rw [← Nat.sub_add_cancel (by omega : 1 ≤ A k)]
  rw [Nat.factorial_succ,Nat.sub_add_cancel (by omega),mul_comm 1000000]
  exact Nat.mul_le_mul_left _ (le_trans (by decide : 1000000 ≤ Nat.factorial 10) f)

theorem Aim.vlower (t : Aim L T) {k : ℕ} (h : 3 ≤ k) (s : k+1 ≤ 6) :
    1000000 * (A k:ℝ) ≤ V T := by
  apply le_trans _ t.many
  exact_mod_cast (amplify h).trans ((A_mono s).trans t.large)

theorem sum_bounds (x : Entry a X) (y : Entry b Y) (lt : Y < X) (e : Q=X+Y ∨ Q=X-Y) :
    (∃ n : ℕ, 45*Q = n) ∧ len X - 1080 ≤ len Q ∧ len Q ≤ len X + 1 := by
  obtain ⟨n,en⟩ := x.scaled
  obtain ⟨m,em⟩ := y.scaled
  have q : 0 < Q := by rcases e with rfl|rfl <;> linarith [y.pos]
  have low : X ≤ 1080*Q := by rcases e with rfl|rfl <;> linarith [x.gap y lt,y.pos]
  have up : Q ≤ 2*X := by rcases e with rfl|rfl <;> linarith [y.pos]
  have l := len_mono x.pos low
  have u := len_mono q up
  rw [len_mul (by norm_num) q] at l
  rw [len_mul (by norm_num) x.pos] at u
  have sm : len 1080 ≤ 1080 := by
    norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1080)]
  have g : len 2 ≤ 1 := by norm_num [len]; linarith [log_two.2]
  refine ⟨?_,by linarith,by linarith⟩
  rcases e with rfl|rfl
  · exact ⟨n+m,by rw [mul_add,en,em,Nat.cast_add]⟩
  · have le : m ≤ n := by exact_mod_cast (show (m:ℚ) ≤ n by linarith)
    exact ⟨n-m,by rw [mul_sub,en,em,Nat.cast_sub le]⟩

theorem denom (h : ∃ n : ℕ, 45*Q = n) (nq : 0 < Q) :
    0 ≤ P Q ∧ 0 ≤ R Q ∧ 0 ≤ V Q ∧ 0.6*V Q ≤ len Q + 45 := by
  obtain ⟨n,f⟩ := h
  have nz : 0 < n := by exact_mod_cast (show (0:ℚ)<n by linarith)
  unfold P R V p r
  rw [scaled_val f nq (.inr (.inr rfl)),scaled_val f nq (.inr (.inl rfl)),
    scaled_val f nq (.inl rfl)]
  have le : 2^padicValNat 2 n ≤ n := Nat.le_of_dvd nz pow_padicValNat_dvd
  have l := log_mono (by positivity) le
  rw [Nat.cast_pow,log_pow,← len_nat n,← f,len_mul (by norm_num) nq] at l
  norm_num at l
  have g : len 45 ≤ 45 := by norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<45)]
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  rw [Int.cast_natCast]
  nlinarith [log_two.1,Nat.cast_nonneg (α:=ℝ) (padicValNat 2 n)]

theorem Aim.cost (t : Aim L T) : len T ≤ 7100 * V T := by
  linarith [t.loghi,t.upper,t.size.2,t.many]

/-- A height comparison for digit values and arbitrary factorials and subfactorials. -/
theorem thin (t : Aim L T) (nz : 0 < Z) (height : (m.factorial:ℚ) ≤ 45*Z)
    (bits : V Z ≤ (m:ℝ)+1080) (h : len Z ≤ len T + 45) : V Z < V T/2 := by
  by_cases hm : A 3 ≤ m
  · have g := len_mono (by positivity : 0 < (m.factorial:ℚ)) height
    rw [len_nat,len_mul (by norm_num) nz] at g
    have q : len 45 ≤ 44 := by
      norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<45)]
    linarith [log_fact_lower (lt_of_lt_of_le (by decide) (large3.trans hm)),W_big hm,
      t.cost,t.size.2,t.many]
  have l : (m:ℝ) ≤ A 3 := by exact_mod_cast (le_of_not_ge hm)
  linarith [t.vlower (by decide : 3 ≤ 3) (by decide),t.size.2,t.many]

theorem lower (t : Aim L T) (hz : Table.Digit Z) (z : Entry m Z) (nb : 0 < B) (hd : 1 ≤ d)
    (scale : Table.Scale T Z B) (h : ∃ n : ℕ, 45*B^d = n) :
    Both (d * V T / 2) (B^d) := by
  have dp : 0 < (d:ℝ) := by positivity
  have de : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have tv : (1000000000:ℝ) ≤ V T := t.size.2.trans t.many
  have b := denom h (pow_pos nb _)
  rw [P_pow,R_pow,V_pow,len_pow] at b
  have l := level_bounds hz.2
  have vz : 0 ≤ V Z := by unfold V; exact_mod_cast (z.val (p:=2) (.inl rfl)).1
  have sh : 20*R Z ≤ V Z := by unfold V R; exact_mod_cast two_large hz.2
  have pt := t.unit
  have rt := t.lower
  have low : 0 ≤ P B := nonneg_of_mul_nonneg_right b.1 dp
  have nr : 0 ≤ R B := nonneg_of_mul_nonneg_right b.2.1 dp
  have nv : 0 ≤ V B := nonneg_of_mul_nonneg_right b.2.2.1 dp
  suffices V T/2 ≤ V B ∧ (V T/2 ≤ P B ∨ V T/2 ≤ R B) by
    unfold Both
    rw [V_pow,P_pow,R_pow,mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left this.1 dp.le,
      this.2.imp (fun q => mul_le_mul_of_nonneg_left q dp.le) (fun q => mul_le_mul_of_nonneg_left q dp.le)⟩
  rcases scale with e|e|e
  · rw [e,P_mul nb z.pos] at pt
    have r := congrArg R e
    have v := congrArg V e
    have bnd := congrArg len e
    rw [R_mul nb z.pos] at r
    rw [V_mul nb z.pos] at v
    rw [len_mul nb z.pos] at bnd
    have f : -45 ≤ len B := by
      apply le_of_mul_le_mul_left _ dp
      linarith [b.2.2.2,mul_nonneg dp.le nv]
    have zlo := thin t z.pos z.bounds.2.2
      (by unfold V; exact_mod_cast (z.val (p:=2) (.inl rfl)).2) (by linarith)
    exact ⟨by linarith,.inr (by linarith)⟩
  · rw [e,V_mul t.pos z.pos,P_mul t.pos z.pos,R_mul t.pos z.pos]
    exact ⟨by linarith,.inr (by linarith)⟩
  · rw [e,V_mul t.pos nb,R_mul t.pos nb] at sh
    have r := congrArg R e
    have p := congrArg P e
    rw [R_mul t.pos nb] at r
    rw [P_mul t.pos nb] at p
    have v := congrArg V e
    rw [V_mul t.pos nb] at v
    exact ⟨by linarith,.inl (by linarith)⟩

variable {n s : ℕ}

/-- A positive natural point satisfying the scale constraint must be even. Thus
factorials and derangements here cannot be rational squares. -/
theorem exposed (t : Aim L T) (hz : Table.Digit Z) (z : Entry a Z) (nb : 0 < B)
    (out : Table.Scale T Z B) (u : UnaryPair m n) (eq : B^(2^s:ℕ) = n) :
    B = n ∧ len T + 45 < len B := by
  have v := (lower t hz z nb (d:=2^s) (by exact Nat.one_le_pow _ _ (by decide)) out
    ⟨45*n,by rw [eq]; push_cast; rfl⟩).1
  rw [eq] at v
  have w : V T / 2 ≤ V n := by
    have d : 1 ≤ ((2^s:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2^s from Nat.one_le_pow _ _ (by decide))
    linarith [le_mul_of_one_le_left (show 0 ≤ V T by linarith [t.many,t.size.2]) d]
  have high : 1086 < padicValNat 2 n := by
    have many := t.many
    unfold V at w many
    rw [padicValRat.of_nat,Int.cast_natCast] at w
    exact_mod_cast (show (1086:ℝ) < padicValNat 2 n by linarith [t.size.2,t.many])
  have nn : n ≠ 0 := by rintro rfl; simp at high
  have hm : 6 ≤ m := by
    by_contra! h
    rcases u with rfl|rfl <;> interval_cases m <;> revert high <;> decide +kernel
  have eb : B = n := by
    cases s with
    | zero => simpa using eq
    | succ k =>
      rw [pow_succ,pow_mul,sq] at eq
      have square : IsSquare n := Rat.isSquare_natCast_iff.mp ⟨_,eq.symm⟩
      rcases u with rfl|rfl
      · exact (factorial_not_square (by omega) square).elim
      exact (Der.nonsquare nn (padicValNat.dvd_of_ne_zero (by omega)) square).elim
  refine ⟨eb,?_⟩
  rw [eb]
  have le : (m.factorial:ℚ) ≤ 3*n := by exact_mod_cast (u.bounds hm).1
  have bits : V n ≤ (m:ℝ)+1080 := by
    unfold V; rw [padicValRat.of_nat,Int.cast_natCast]
    have g : padicValNat 2 n ≤ m+1080 := by
      rcases u with rfl|rfl
      · exact (padicValNat_factorial_le 2 m).trans (by omega)
      have := der_low hm; omega
    exact_mod_cast g
  exact lt_of_not_ge fun h => w.not_gt (thin t (by positivity) (m:=m)
    (by linarith [Nat.cast_nonneg (α:=ℚ) n]) bits h)

theorem no_unary {t : ℕ} (ht : Target t) (bits : 512 ∣ t) (st : Der.Strong t)
    (aim : Aim L t) (hz : Table.Digit Z) (nz : 0 < Z) (nb : 0 < B)
    (out : Table.Scale t Z B) (u : UnaryPair m n) (eq : B^(2^s:ℕ) = n) : False := by
  obtain ⟨a,z⟩ := entry hz nz
  obtain ⟨value,big⟩ := exposed aim hz z nb out u eq
  have nn : 0 < n := by exact_mod_cast (value ▸ nb : 0 < (n:ℚ))
  have g : len B ≤ len t + len Z ∧ (B = t*Z ∨ Z = t*B) := by
    rcases out with e|e|e
    · have h := congrArg len e
      rw [len_mul nb nz] at h
      linarith [short_len z]
    · exact ⟨by rw [e,len_mul aim.pos nz],.inl e⟩
    exact ⟨by rw [e,len_mul aim.pos nb]; linarith [aim.loglo],.inr e⟩
  have ha : 0 < a := by
    by_contra! h
    obtain rfl : a=0 := by omega
    have f := len_mono nz z.bounds.2.1
    norm_num [len] at f
    have sm : len Z ≤ 23 := by
      unfold len; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)]
    linarith [g.1]
  obtain ⟨ha6,wa,forms,_⟩ := z.big ha
  obtain ⟨b,hb,e⟩ : ∃ b : ℕ, UnaryPair a b ∧ Z=b := by
    rcases forms with e|e
    · exact ⟨_,.inl rfl,e⟩
    exact ⟨_,.inr rfl,e⟩
  have bp : 0 < b := by exact_mod_cast (e ▸ nz : 0 < (b:ℚ))
  have rel : n = t*b ∨ b = t*n := by rw [value,e] at g; exact_mod_cast g.2
  rcases u with rfl|rfl <;> rcases hb with rfl|rfl
  · apply short_interval wa ha6 bits ht.three
    rcases rel with h|h
    · rcases short_factorial_ratio h (lt_trans (by decide : 1 < 444) ht.large) ht.three with ⟨rfl,q⟩|⟨rfl,q⟩
      · exact .inr (.inr (.inl q))
      exact .inr (.inr (.inr q))
    rcases short_factorial_ratio h (lt_trans (by decide : 1 < 444) ht.large) ht.three with ⟨_,q⟩|⟨_,q⟩
    · exact .inl q
    exact .inr (.inl q)
  · exact rel.elim (Der.no_reverse_fact st) (Der.no_der_ratio st nn (.inl rfl))
  · exact rel.elim (Der.no_der_ratio st bp (.inl rfl)) (Der.no_reverse_fact st)
  exact rel.elim (Der.no_der_ratio st bp (.inr rfl)) (Der.no_der_ratio st nn (.inr rfl))

theorem first_size (t : Aim L T) (x : Entry a X) (hd : 1 ≤ d)
    (low : d * V T / 2 ≤ V Q) (den : 0.6*V Q ≤ len Q+45)
    (le : len Q ≤ len X + 1) : A 5 ≤ a := by
  by_contra! h
  have g := len_mono x.pos (x.bounds.2.1.trans
    (show (24:ℚ)*a.factorial ≤ 24*A 6 by rw [A_succ 5]; gcongr))
  have an := lt_of_lt_of_le (by decide : 0 < 1000000000) (large3.trans (A_mono (by decide : 3 ≤ 6)))
  rw [len_mul (by norm_num) (by exact_mod_cast an : 0 < (A 6:ℚ)),len_nat] at g
  have sm : len 24 ≤ 23 := by norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)]
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have tv : (1000000000:ℝ) ≤ V T := t.size.2.trans t.many
  have av : (A 6:ℝ) ≤ V T := (Nat.cast_le.mpr t.large).trans t.many
  have ap : 0 < (A 6:ℝ) := by exact_mod_cast an
  have lg := log_le_sub_one_of_pos (show 0 < (A 6:ℝ)/100 from div_pos ap (by norm_num))
  rw [log_div ap.ne' (by norm_num)] at lg
  linarith [le_mul_of_one_le_left (show 0 ≤ V T by linarith) dp,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

end
end ThreeFours.QDomain.Growth

namespace ThreeFours.QDomain.Growth
open Cancel Real
noncomputable section
set_option maxHeartbeats 1500000
variable {L a b m d s : ℕ} {T Z B X Y Q : ℚ}

theorem sum_compare (t : Aim L T) (x : Entry a X) (z : Entry m Z) (ha : A 5 ≤ a)
    (hd : 1 ≤ d) (cap : Cap a (d*V T/2) (B^d))
    (bounds : len X - 1080 ≤ len (B^d) ∧ len (B^d) ≤ len X + 1)
    (nb : 0 < B) (e : Table.Scale T Z B) :
    A 3 ≤ m ∧ 0.99 * W a ≤ d * len Z ∧ d * len Z ≤ 1.01 * W a := by
  have lg := (A_mono (by decide : 3 ≤ 5)).trans ha
  have aa : (1000000000:ℝ) ≤ a := by exact_mod_cast large3.trans lg
  have la := (log_step (by decide : 3 ≤ 3)).trans_le
    (log_mono (lt_of_lt_of_le (by decide) (large3.trans (A_mono (by decide : 3 ≤ 4))))
      ((A_mono (by decide : 4 ≤ 5)).trans ha))
  have large : 100000000*(a:ℝ) ≤ W a := by
    rw [W,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [log_large (le_refl (A 3))]) (by positivity)
  have dp : 0 < (d:ℝ) := by positivity
  have tv := t.size.2.trans t.many
  have r : d * len T ≤ 30000 * (a:ℝ) := by
    linarith [cap.1,mul_le_mul_of_nonneg_left t.cost dp.le]
  have u : d * V T ≤ 4 * (a:ℝ) := by linarith [cap.1]
  rw [len_pow] at bounds
  have k := precise x lg
  have dist : -(30000*(a:ℝ)) ≤ d * len B - d * len Z ∧
      d * len B - d * len Z ≤ 30000*(a:ℝ) := by
    rcases e with e|e|e
    · have h := congrArg len e
      rw [len_mul nb z.pos] at h
      have l := mul_le_mul_of_nonneg_left (short_len z) dp.le
      have v := mul_le_mul_of_nonneg_left tv dp.le
      linarith [congrArg (fun w : ℝ => d*w) h]
    · rw [e,len_mul t.pos z.pos]
      constructor <;> linarith [mul_le_mul_of_nonneg_left t.loglo dp.le]
    · rw [e,len_mul t.pos nb]
      constructor <;> linarith [mul_le_mul_of_nonneg_left t.loglo dp.le]
  have h : 0.99 * W a ≤ d * len Z ∧ d * len Z ≤ 1.01 * W a := by
    constructor <;> linarith
  refine ⟨?_,h⟩
  by_contra! sm
  have f := len_mono z.pos (z.bounds.2.1.trans
    (show (24:ℚ)*m.factorial ≤ 24*A 4 by rw [A_succ 3]; gcongr))
  have n := lt_of_lt_of_le (by decide : 0 < 1000000000) (large3.trans (A_mono (by decide : 3 ≤ 4)))
  rw [len_mul (by norm_num) (by exact_mod_cast n : 0 < (A 4:ℚ)),len_nat] at f
  have q : len 24 ≤ 23 := by norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)]
  have vv : len Z ≤ V T := by
    linarith [t.vlower (by decide : 3 ≤ 4) (by decide),
      log_le_sub_one_of_pos (by exact_mod_cast n : 0 < (A 4:ℝ))]
  linarith [mul_le_mul_of_nonneg_left vv dp.le]

theorem equal_input (t : Aim L T) (x : Entry a X) (z : Entry a Z) (ha : A 3 ≤ a)
    (bounds : len X - 1080 ≤ len B ∧ len B ≤ len X + 1)
    (nb : 0 < B) (e : Table.Scale T Z B) (cap : 1*V T/2 ≤ 2*a) : False := by
  have ap : 0 < a := lt_of_lt_of_le (by decide) (large3.trans ha)
  have u := len_mono x.pos ((x.big ap).2.2.2.2.trans (z.big ap).2.2.2.1)
  have v := len_mono z.pos ((z.big ap).2.2.2.2.trans (x.big ap).2.2.2.1)
  rw [len_mul (by norm_num) z.pos] at u
  rw [len_mul (by norm_num) x.pos] at v
  have f : len 3 ≤ 2 := by norm_num [len]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  rcases e with e|e|e
  · have g := congrArg len e
    rw [len_mul nb z.pos] at g
    have r := W_big ha
    have c := precise x ha
    have l := precise z ha
    have h := t.cost
    linarith [large_W ha]
  · rw [e,len_mul t.pos z.pos] at bounds; linarith [t.loglo]
  · have g := congrArg len e
    rw [len_mul t.pos nb] at g
    linarith [t.loglo]

theorem final_gap (t : Aim L T) (x : Entry a X) (z : Entry m Z) (ha : A 5 ≤ a)
    (hd : 1 ≤ d) (ds : d = 2^s) (cap : Cap a (d*V T/2) (B^d))
    (bounds : len X - 1080 ≤ len (B^d) ∧ len (B^d) ≤ len X + 1)
    (nb : 0 < B) (e : Table.Scale T Z B) : False := by
  obtain ⟨hm,lo,hi⟩ := sum_compare t x z ha hd cap bounds nb e
  have g := (A_mono (by decide : 3 ≤ 5)).trans ha
  have aa := large3.trans g
  have mm := large3.trans hm
  have ap : 0 < a := by omega
  have mp : 0 < m := by omega
  have wa := (x.big ap).2.1
  have wm := (z.big mp).2.1
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have big := large_W g
  have l := precise z hm
  have d0 : 0 < (d:ℝ) := by linarith
  have le : 0.9999*W m ≤ d*len Z := l.1.trans (le_mul_of_one_le_left
    (by linarith [large_W hm]) dp)
  have fit : Fit m d (d*len Z) := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left l.1 d0.le,
      mul_le_mul_of_nonneg_left l.2 d0.le,mul_nonneg d0.le (show 0 ≤ W m by linarith [large_W hm])]
  rcases lt_trichotomy a m with h|rfl|h
  · have sp : 5*a ≤ 2*m := digit_gap wm wa (by omega) h
    have q : (5:ℝ)*a ≤ 2*m := by exact_mod_cast sp
    have r := W_scaled h.le mp (show (a:ℝ) ≤ 0.4*m by linarith)
    linarith
  · have d1 : d=1 := by
      by_contra v
      have q : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      linarith [mul_le_mul_of_nonneg_right q (show 0 ≤ len Z by linarith)]
    rw [d1] at bounds cap
    rw [pow_one] at bounds cap
    rw [Nat.cast_one] at cap
    exact equal_input t x z g bounds nb e cap.1
  rcases gap wa wm g h with pair|sep
  · subst d; exact no_adjacent g pair (.inr (.inl ⟨lo,hi⟩)) fit
  have low := low_product g hm h (show 0.6*W a ≤ d*len Z by linarith) fit
  have f := tiny_square g sep
  have qa : (1000000000:ℝ) ≤ a := by exact_mod_cast aa
  have square : IsSquare (B^d) := by
    cases s with
    | zero =>
      rw [ds,pow_zero] at low
      norm_num at low
      nlinarith
    | succ k =>
      rw [ds,pow_succ (2:ℕ) k,pow_mul,sq]
      exact ⟨_,rfl⟩
  have u : (d:ℝ) ≤ d * V T / 2 := by
    linarith [mul_le_mul_of_nonneg_left (t.size.2.trans t.many) d0.le]
  have height := cap.2 square
  nlinarith [sq_nonneg ((d:ℝ)-m)]

end
end ThreeFours.QDomain.Growth
