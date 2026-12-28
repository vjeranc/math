import Proofs.Expressions.Real.MinimumFor91.SharedRadicalGrowth

namespace ThreeFours.NinetyOne.Geo
open Nat hiding log log_pow
open QDomain Cancel QDomain.Growth
open Real (log log_pow)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {n m k a i j d b : ℕ} {X Y R Z q : ℚ}

def J (x : ℚ) : ℝ := len x - padicValRat 7 x * log 91
theorem lambda : 4 < log 91 ∧ log 91 < 5 := by
  have a : log (2^6) ≤ log 91 := Real.log_le_log (by norm_num) (by norm_num)
  have b : log 91 ≤ log (2^7) := Real.log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at a b
  norm_num at a b
  exact ⟨by linarith [Real.log_two_gt_d9],by linarith [Growth.log_two.2]⟩

theorem J_mul (hx : 0 < X) (hy : 0 < Y) : J (X*Y) = J X + J Y := by
  rw [J,len_mul hx hy,padicValRat.mul hx.ne' hy.ne',Int.cast_add,J,J]; ring
theorem J_div (hx : 0 < X) (hy : 0 < Y) : J (X/Y) = J X - J Y := by
  rw [J,len_div hx hy,padicValRat.div hx.ne' hy.ne',Int.cast_sub,J,J]; ring
theorem J_pow (X : ℚ) (d : ℕ) : J (X^d) = d*J X := by
  rw [J,len_pow,padicValRat.pow,Int.cast_mul,Int.cast_natCast,J]; ring
theorem J_zpow (X : ℚ) (d : ℤ) : J (X^d) = d*J X := by
  rw [J,len_zpow,padicValRat.zpow,Int.cast_mul,J]; ring
theorem J_T (k : ℕ) : J (T k) = 0 := by
  rw [T,J_pow,J,show padicValRat 7 (91:ℚ)=1 by decide +kernel]
  simp [len]

/-- The height is the logarithm of the rational left after removing
the power of 91. -/
theorem J_is_log (hx : 0 < X) : J X = log (axis91.rep X : ℝ) := by
  have hp : (X:ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [TargetScale.rep,Rat.cast_div,Rat.cast_zpow,Real.log_div hp (by norm_num; positivity),
    Real.log_zpow]
  simp [J,len,axis91]

/-- Equality of heights detects the entire orbit under integer powers of 91. -/
theorem J_eq_iff (hx : 0 < X) (hy : 0 < Y) :
    J X = J Y ↔ ∃ k : ℤ, X = Y * (91:ℚ)^k := by
  have px : (0:ℝ) < axis91.rep X := by exact_mod_cast axis91.rep_pos hx
  have py : (0:ℝ) < axis91.rep Y := by exact_mod_cast axis91.rep_pos hy
  rw [J_is_log hx,J_is_log hy,Real.log_injOn_pos.eq_iff px py,
    Rat.cast_inj,axis91.orbit_iff hy,Nat.cast_ofNat]

theorem Linked.height (e : Linked X Y) (hx : 0 < X) (hy : 0 < Y) : J X = J Y := by
  obtain ⟨k,h|h⟩ := e
  · exact (J_eq_iff hx hy).mpr ⟨↑(2^k:ℕ),by rw [zpow_natCast,h,T,mul_comm]⟩
  exact ((J_eq_iff hy hx).mpr ⟨↑(2^k:ℕ),by rw [zpow_natCast,h,T,mul_comm]⟩).symm

theorem d7bound (l : 6 ≤ n) : 6 * padicValNat 7 (D n) ≤ n := by
  by_cases d : 7 ∣ D n
  · rw [Ratio.seven (by omega) d]
    have aux (k : ℕ) : 6*k+1 ≤ 7^k := by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    have := (aux _).trans (Nat.le_of_dvd (by omega : 0<n-1) (pow_padicValNat_dvd (p:=7)))
    omega
  rw [padicValNat.eq_zero_of_not_dvd d]; omega

theorem entry7 (x : Entry n X) : 0 ≤ padicValRat 7 X ∧ 6 * padicValRat 7 X ≤ n + 18 := by
  cases x with
  | small l u =>
    obtain ⟨a,e⟩ := u
    have h : padicValRat 7 X = padicValNat 7 a := by
      have z := congrArg (padicValRat 7) e
      rw [padicValRat.of_nat,padicValRat.mul (by decide) (by linarith),
        show padicValRat 7 (45:ℚ)=0 by decide +kernel,zero_add] at z
      exact z
    have lo : 1 ≤ a := by exact_mod_cast (show (1:ℚ) ≤ a by linarith)
    have hi : a ≤ 1080 := by exact_mod_cast (show (a:ℚ) ≤ 1080 by linarith)
    have nz : ¬7^4 ∣ a := by intro d; have := Nat.le_of_dvd lo d; omega
    rw [padicValNat_dvd_iff_le (by omega : a≠0)] at nz
    rw [h]; omega
  | fact w l =>
    have := v_bounds 7 n (by decide)
    change 0 ≤ v 7 n ∧ 6*v 7 n ≤ _; omega
  | der w l =>
    have := d7bound l
    rw [padicValRat.of_nat]; omega

theorem J_est (x : Entry n X) :
    W n - 2*n - 64 ≤ J X ∧ J X ≤ W n + 24 := by
  have a := log_entry x
  have b : (0:ℝ) ≤ padicValRat 7 X := by exact_mod_cast (entry7 x).1
  have c : 6*(padicValRat 7 X:ℝ) ≤ n + 18 := by exact_mod_cast (entry7 x).2
  unfold J
  have f := mul_le_mul_of_nonneg_left lambda.2.le b
  have g := mul_nonneg b (show 0 ≤ log 91 by linarith [lambda.1])
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem J_upper (x : Entry n X) (h : 0 < n) : J X ≤ W n := by
  have z := len_mono x.pos (x.big h).2.2.2.2
  rw [len_nat] at z
  have t := z.trans (log_fact h)
  unfold J
  have u :=
    (mul_nonneg (show (0:ℝ) ≤ padicValRat 7 X by exact_mod_cast (entry7 x).1) (show 0 ≤ log 91 by linarith [lambda.1]))
  linarith

theorem J_precise (x : Entry n X) (h : A 3 ≤ n) : 0.9998*W n ≤ J X ∧ J X ≤ W n := by
  have g := large3.trans h
  have u : (1000000000:ℝ) ≤ n := by exact_mod_cast g
  exact ⟨by linarith [W_big h,(J_est x).1],J_upper x (by omega)⟩

theorem log_base (h : 265 ≤ a) : 4.8 ≤ log a := by
  have u := Growth.log_mono (by decide : 0 < 2^8) (by omega : 2^8 ≤ a)
  rw [Nat.cast_pow,log_pow] at u; norm_num at u
  linarith [Growth.log_two.1]

theorem J_pos (x : Entry a X) (h : 265 ≤ a) : 0 < J X := by
  have l := (J_est x).1
  have p : (265:ℝ) ≤ a := by exact_mod_cast h
  unfold W at l
  nlinarith [log_base h]

/-- Every non-initial point on a high ray has a very large odd last input. -/
structure Peak (X : ℚ) (a n : ℕ) : Prop where
  written : Writes 1 n
  large : A 3 ≤ n
  odd : ¬2 ∣ n
  small : (a:ℝ) ≤ log n
  eq : X = D n

theorem _root_.ThreeFours.SingleDigit.Ray.classify (x : Ray X a i) : X = a.factorial ∨ ∃ n, Peak X a n := by
  cases i with
  | zero => exact .inl x.eq
  | succ i =>
    right
    let t := path a i
    have h := x.base.2
    have l : a.factorial ≤ t := path_le h _
    have b : 265 ≤ t := h.trans ((Nat.self_le_factorial a).trans l)
    have g := der_bounds (show 3 ≤ t by omega)
    have f : (t-1).factorial < D t := by
      have e : t.factorial = t*(t-1).factorial := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using factorial_succ (t-1)
      have := Nat.mul_lt_mul_of_pos_right (show 3 < t by omega) (Nat.factorial_pos (t-1))
      omega
    have big : A 3 ≤ D t := by
      have u : A 2 < t := (show A 2 < (265:ℕ).factorial by rw [A_eq]; decide +kernel).trans_le
        ((Nat.factorial_le h).trans l)
      rw [A_succ]; exact (Nat.factorial_le (by omega : A 2 ≤ t-1)).trans f.le
    have nz := (path_big h i).2
    have oo : ¬2 ∣ D t := by have := derParity t; change 2 ∣ t at nz; omega
    have gt := (UnaryPair.bounds (m:=t) (.inr rfl) (by omega)).2.2
    have sz : (a:ℝ) ≤ log (D t) := by
      have u := log_fact_lower (show 0 < a by omega)
      have r := Growth.log_mono (Nat.factorial_pos a) (l.trans gt.le)
      unfold W at u
      nlinarith [log_base h,Nat.cast_nonneg (α:=ℝ) a]
    exact ⟨D t,⟨(path_write x.base i).der,big,oo,sz,
      by rw [x.eq,show path a (i+1)=hop t from Function.iterate_succ_apply' ..]; rfl⟩⟩

theorem Peak.entry (t : Peak X a n) : Entry n X := by
  rw [t.eq]
  exact .der t.written (by have := large3.trans t.large; omega)

theorem _root_.ThreeFours.SingleDigit.Ray.positive (x : Ray X a i) : 0 < J X := by
  rcases x.classify with r|⟨n,t⟩
  · rw [r]; exact J_pos (.fact x.base.1 (by have := x.base.2; omega)) x.base.2
  exact J_pos t.entry (by have := large3.trans t.large; omega)

end
end ThreeFours.NinetyOne.Geo
