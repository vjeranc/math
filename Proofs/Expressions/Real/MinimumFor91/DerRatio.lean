import Proofs.Expressions.Real.MinimumFor91.DerangementGap
import Proofs.Expressions.Real.MinimumFor91.Square

namespace ThreeFours.NinetyOne.Ratio
open Nat QDomain Cancel
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "D" => numDerangements
variable {k m n a b : ℕ}

theorem not163 (m : ℕ) : D m ≠ 163 := by
  by_cases hm : 6 ≤ m
  · have := Nat.factorial_le hm
    rw [show factorial 6=720 by decide] at this
    have := der_bounds (show 3 ≤ m by omega)
    omega
  interval_cases m <;> decide

theorem der_der (hk : 0 < k) (hm : 0 < D m) (e : D n = 91^k * D m) : False := by
  obtain g|⟨hn,lt⟩ := gap hk hm e
  · exact not163 _ g
  have hi : m < n := by
    by_contra! l
    have := Nat.factorial_le l
    have := der_bounds (show 3 ≤ m by omega)
    have := der_bounds (show 3 ≤ n by omega)
    have := Nat.mul_lt_mul_of_pos_right
      (show 3 < 91^k from lt_of_lt_of_le (by decide : 3 < 91) (Nat.le_self_pow hk.ne' _)) hm
    omega
  have lo : n-4 < m := by
    by_contra! l
    have b : D m ≤ m.factorial := by
      by_cases lg : 3 ≤ m
      · have := der_bounds lg; omega
      interval_cases m <;> decide
    exact lt.not_ge (b.trans (Nat.factorial_le l))
  have par := congrArg (· % 2) e
  rw [Nat.mul_mod,show 91^k%2=1 by rw [Nat.pow_mod]; simp,one_mul,Nat.mod_mod,
    derParity,derParity] at par
  have f : n=m+2 := by omega
  subst n
  have div : D m ∣ D (m+2) := by rw [e]; exact dvd_mul_left _ _
  rw [numDerangements_add_two,mul_add] at div
  have r := (Nat.dvd_add_right (dvd_mul_left (D m) (m+1))).mp div
  have p : D m ∣ m+1 := by
    by_cases h : (m+1)%2=0
    · have eq := der_even h
      rw [Nat.add_sub_cancel] at eq
      rw [eq,mul_add,mul_one] at r
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)).mp r
    · have eq := der_odd (show (m+1)%2=1 by omega)
      rw [Nat.add_sub_cancel] at eq
      apply (Nat.dvd_add_right r).mp
      simpa only [mul_add,mul_one] using (show D m ∣ (m+1)*(D (m+1)+1) by
        rw [eq]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have := Nat.le_of_dvd (by omega : 0 < m+1) p
  have z := (show UnaryPair m (D m) from .inr rfl).bounds (by omega)
  have lg := Nat.factorial_le (show 6 ≤ m-1 by omega)
  rw [show factorial 6=720 by decide] at lg
  have g : m*720 ≤ m.factorial := by
    refine (Nat.mul_le_mul_left m lg).trans_eq ?_
    exact (Nat.factorial_succ (m-1) |>.symm |> fun h => by simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using h)
  omega

theorem der_fact (hk : 0 < k) (e : D n = 91^k * a.factorial) : False := by
  obtain g|⟨hn,lt⟩ := gap hk (Nat.factorial_pos _) e
  · have := fact2 a
    rw [g,show padicValNat 2 163 = 0 by decide +kernel] at this
    have ha : a ≤ 1 := by omega
    interval_cases a <;> revert g <;> decide
  have ha : n-4 < a := lt_of_not_ge (fun h => lt.not_ge (Nat.factorial_le h))
  have f := der_low (show 6 ≤ n by omega)
  rw [e,padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),padicValNat.pow,
    show padicValNat 2 91=0 by decide +kernel] at f
  have := fact2 a
  omega

theorem fact_der (hk : 0 < k) (hm : 0 < D m) (e : a.factorial = 91^k * D m) : False := by
  have big : 13 ≤ a := (Nat.Prime.dvd_factorial (by decide : Nat.Prime 13)).mp
    (by rw [e]; exact dvd_mul_of_dvd_left (dvd_trans (by decide : 13 ∣ 91)
      (dvd_pow_self _ hk.ne')) _)
  have f := fact2 a
  rw [e,padicValNat.mul (by positivity) hm.ne',padicValNat.pow,
    show padicValNat 2 91=0 by decide +kernel] at f
  by_cases sm : m < 6
  · have u : padicValNat 2 (D m) ≤ 5 := by interval_cases m <;> decide +kernel
    omega
  have sub := der_low (show 6 ≤ m by omega)
  have le : m ≤ a := by
    by_contra! h
    have hi := (Nat.factorial_le (show a+1 ≤ m by omega)).trans (der_bounds (by omega : 3 ≤ m)).1
    rw [Nat.factorial_succ] at hi
    have g : D m ≤ a.factorial := by rw [e]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have := Nat.mul_lt_mul_of_pos_right (show 3 < a+1 by omega) (Nat.factorial_pos a)
    omega
  omega

open Checks Depth
private def ps : List ℕ := [2,7,13,31]
private def c : Chart := ⟨ps,eval% edges ps,[],eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
private theorem cl : c.Closed := by decide +kernel
private abbrev R := ZMod c.M
private def ts : List ℕ := eval% close (fun x => x*7%c.M) 128 [7]
private theorem loop : 7 ∈ ts ∧ ∀ t ∈ ts, t*7%c.M ∈ ts := by decide +kernel
private theorem here {k : ℕ} (hk : 0 < k) : ∃ t ∈ ts, (7:R)^k = t := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|h
    · exact ⟨7,loop.1,by norm_num⟩
    obtain ⟨t,mt,e⟩ := ih h
    exact ⟨_,loop.2 t mt,by rw [pow_succ,e,ZMod.natCast_mod,Nat.cast_mul]; norm_num⟩

theorem divisor (w : Writes 1 n) (dv : n ∣ 91^k) : n=1 := by
  have test : ∀ i ∈ c.mag, ¬ 2 ∣ i → (¬13 ∣ i) ∧ ∀ t ∈ ts, (i:R) ≠ t := by decide +kernel
  obtain ⟨i,hi,e⟩ := cl.digit (x:=n) (by simpa [Atom] using w)
  rw [Nat.abs_cast] at e
  have h : (n:R) = i := (Rep.nat _).unique e
  have same {u : ℕ} (d : u ∣ c.M) : u ∣ n ↔ u ∣ i := by
    have z := congrArg (ZMod.castHom d (ZMod u)) h
    rw [map_natCast,map_natCast] at z
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff,z]
  have f := test _ hi (fun a => (by decide : ¬2 ∣ 91)
    (Nat.prime_two.dvd_of_dvd_pow (dvd_trans ((same (by decide)).mpr a) dv)))
  have co : Nat.Coprime n 13 :=
    ((show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr (mt (same (by decide)).mp f.1)).symm
  rw [show 91=7*13 by decide,mul_pow] at dv
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp
    ((co.pow_right k).dvd_of_dvd_mul_right dv)
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · simp
  obtain ⟨t,mt,g⟩ := here hj
  exact (f.2 _ mt (h.symm.trans (by push_cast; exact g))).elim

theorem natural (hk : 0 < k) (w : Writes 1 n) (hn : 0 < n) (hm : 0 < D m)
    (e : 91^k = D m * n ∨ D m = 91^k * n ∨ n = 91^k * D m) : False := by
  rcases e with e|e
  · have eq := divisor w (show n ∣ 91^k by rw [e]; exact dvd_mul_left _ _)
    rw [eq,mul_one] at e
    exact no_der hk e.symm
  by_cases h : 265 ≤ n
  · obtain ⟨a,_,rfl|rfl⟩ := w.origin h
    · exact e.elim (der_fact hk) (fact_der hk hm)
    · exact e.elim (der_der hk hn) (der_der hk hm)
  have z : n ≤ 24 := by
    have := w.oneShape
    have b := this.seed (by positivity) ⟨n,by simp⟩
    rcases b with ⟨a,ha,ea⟩|u|u|u
    · have eq : n=a := by exact_mod_cast ea
      have := ha.size
      omega
    all_goals have : (1:ℝ) ≤ n := by exact_mod_cast hn
              linarith
  rcases e with e|e
  · obtain g|⟨lg,lt⟩ := gap hk hn e
    · omega
    have := Nat.factorial_le (show 5 ≤ m-4 by omega)
    rw [show factorial 5=120 by decide] at this
    omega
  have t := Nat.le_self_pow hk.ne' 91
  have := Nat.le_mul_of_pos_right (91^k) hm
  omega

private theorem frac_bad {x : ℚ} (hm : 0 < D m) (e : Table.Scale ((91:ℚ)^k) x (D m))
    {a b p : ℕ} (eq : x = (a:ℚ)/b) (l : 0 < a) (lt : a < b) (pr : Nat.Prime p)
    (db : p ∣ b) (na : ¬p ∣ 91*a) (ev : 2 ∣ a) (odd : ¬2 ∣ b) : False := by
  subst x
  have hb : (0:ℚ) < b := by exact_mod_cast l.trans lt
  rcases e with e|e|e
  · rw [← mul_div_assoc] at e
    have f : 91^k*b = D m * a := by exact_mod_cast (eq_div_iff hb.ne').mp e
    have d : 2 ∣ 91^k*b := by rw [f]; exact dvd_mul_of_dvd_right ev _
    exact (Nat.prime_two.dvd_mul.mp d).elim
      (fun z => (by decide : ¬2 ∣ 91) (Nat.prime_two.dvd_of_dvd_pow z)) odd
  · rw [← mul_div_assoc] at e
    have f : D m*b = 91^k*a := by exact_mod_cast (eq_div_iff hb.ne').mp e
    have d : p ∣ 91^k*a := by rw [← f]; exact dvd_mul_of_dvd_right db _
    exact (pr.dvd_mul.mp d).elim
      (fun z => na (dvd_mul_of_dvd_left (pr.dvd_of_dvd_pow z) _)) (fun z => na (dvd_mul_of_dvd_right z _))
  have u := (div_lt_one hb).mpr (show (a:ℚ)<b by exact_mod_cast lt)
  have v := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 91) (n:=k)
  exact (u.trans_le (one_le_mul_of_one_le_of_one_le v (by exact_mod_cast hm : (1:ℚ) ≤ D m))).ne e

theorem direct {Z : ℚ} (w : Digit Z) (hm : 0 < (D m:ℚ)) (f : Table.Scale (T k) Z (D m)) :
    False := by
  have h : 0 < D m := by exact_mod_cast hm
  unfold T at f
  have s := w.2.oneShape.seed (Rat.cast_nonneg.mpr w.1.le) ⟨Z,rfl⟩
  rcases s with ⟨n,_,e⟩|e|e|e
  · have eq : Z = n := by exact_mod_cast e
    subst Z
    have nz : 0 < n := by exact_mod_cast w.1
    refine natural (by positivity : 0 < 2^k) (by simpa [Atom] using w.2) nz h ?_
    unfold Table.Scale at f
    exact_mod_cast f
  · have eq : Z = 2/5 := by apply Rat.cast_injective (α := ℝ); push_cast; exact e
    exact frac_bad (a:=2) (b:=5) (p:=5) h f (by simpa using eq)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have eq : Z = 4/9 := by apply Rat.cast_injective (α := ℝ); push_cast; exact e
    exact frac_bad (a:=4) (b:=9) (p:=3) h f (by simpa using eq)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have eq : Z = 2/3 := by apply Rat.cast_injective (α := ℝ); push_cast; exact e
    exact frac_bad (a:=2) (b:=3) (p:=3) h f (by simpa using eq)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end ThreeFours.NinetyOne.Ratio
