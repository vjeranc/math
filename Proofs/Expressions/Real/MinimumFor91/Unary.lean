import Proofs.Expressions.Real.MinimumFor91.NonpositiveValuationProducts

namespace ThreeFours.NinetyOne.Unary
open Nat QDomain Cancel
set_option autoImplicit false
set_option maxHeartbeats 1500000
local notation "D" => numDerangements
variable {k m n a b s : ℕ} {Z B : ℚ}

theorem even_int (w : Digit Z) (l : 0 < p Z) : ∃ n : ℕ, Z=n ∧ 2 ∣ n ∧ 265 ≤ n := by
  obtain ⟨a,i,_,ha,_,e⟩ := HSet.normal ⟨w.1.le,w.2⟩ l
  have t := hop_iter (ha.trans (Nat.self_le_factorial a)) (Nat.dvd_factorial (by decide : 0 < 2)
    (by omega)) i
  exact ⟨_,e,t.2,t.1⟩

theorem even_out (w : Digit Z) (l : 0 < p Z) (f : Table.Scale (T k) Z B)
    (e : B^(2^s:ℕ) = (n:ℚ)) : 2 ∣ n := by
  obtain ⟨a,rfl,ev,_⟩ := even_int w l
  have d : 2 ∣ a^(2^s:ℕ) := dvd_trans ev (dvd_pow_self _ (by positivity))
  have odd : ¬2 ∣ 91^(2^(k+s):ℕ) :=
    fun z => (by decide : ¬2 ∣ 91) (Nat.prime_two.dvd_of_dvd_pow z)
  rcases f with f|f|f
  · have eq := congrArg (· ^ (2^s:ℕ)) f
    rw [Tpow,mul_pow,e] at eq
    unfold T at eq
    have r : 91^(2^(k+s):ℕ) = n*a^(2^s:ℕ) := by exact_mod_cast eq
    exact (odd (by rw [r]; exact dvd_mul_of_dvd_right d _)).elim
  · rw [f,mul_pow,Tpow,T] at e
    have r : 91^(2^(k+s):ℕ) * a^(2^s:ℕ) = n := by exact_mod_cast e
    rw [← r]; exact dvd_mul_of_dvd_right d _
  · have eq := congrArg (· ^ (2^s:ℕ)) f
    rw [mul_pow,Tpow,e,T] at eq
    have r : a^(2^s:ℕ) = 91^(2^(k+s):ℕ) * n := by exact_mod_cast eq
    rw [r] at d
    exact (Nat.prime_two.dvd_mul.mp d).resolve_left odd

theorem nonsquare (w : Digit Z) (l : 0 < p Z) (f : Table.Scale (T k) Z B)
    (e : B^(2^s:ℕ) = (n:ℚ)) (h : 2 ∣ n → ¬IsSquare n) : B = n := by
  cases s with
  | zero => simpa using e
  | succ s =>
    rw [pow_succ (2:ℕ),pow_mul] at e
    exact (h (even_out w l f (s:=s+1) (by rwa [pow_succ (2:ℕ),pow_mul]))
      (Rat.isSquare_natCast_iff.mp ⟨_,by rw [← e,sq]⟩)).elim

theorem der (w : Digit Z) (l : 0 < p Z) (hb : 0 < B) (f : Table.Scale (T k) Z B)
    (e : B^(2^s:ℕ) = (D m:ℚ)) : False := by
  have pos := (pow_pos hb _).trans_eq e
  have nz : D m ≠ 0 := (show 0 < D m by exact_mod_cast pos).ne'
  have r := nonsquare w l f e (Der.nonsquare nz)
  exact Ratio.direct w pos (r ▸ f)

theorem short (hk : 0 < k) (e : a.factorial = 91^k * b.factorial) : a = b+1 ∧ a=91^k := by
  have cop : ¬ 3 ∣ 91^k := fun h =>
    (by decide : ¬ 3 ∣ 91) (Nat.prime_three.dvd_of_dvd_pow h)
  rcases short_factorial_ratio e (one_lt_pow₀ (by decide : 1 < 91) hk.ne') cop with h|⟨_,q⟩
  · exact ⟨h.1,h.2.symm⟩
  have ev : 2 ∣ 91^k := by
    rw [q]
    rcases (show 2 ∣ a ∨ 2 ∣ a-1 by omega) with z|z
    · exact dvd_mul_of_dvd_left z _
    · exact dvd_mul_of_dvd_right z _
  exact absurd (Nat.prime_two.dvd_of_dvd_pow ev) (by decide : ¬ 2 ∣ 91)

theorem fact (w : Digit Z) (l : 0 < p Z) (f : Table.Scale (T k) Z B)
    (e : B^(2^s:ℕ) = (m.factorial:ℚ)) : False := by
  have r := nonsquare w l f e (by
    intro ev
    exact factorial_not_square ((Nat.prime_two.dvd_factorial).mp ev))
  subst B
  obtain ⟨a,rfl,ev,lg⟩ := even_int w l
  have wa : Writes 1 a := by simpa [Atom] using w.2
  obtain ⟨i,wi,g⟩ := wa.origin lg
  have hk : 0 < (2^k:ℕ) := by positivity
  have b : 91^(2^k:ℕ) = m.factorial*a ∨ m.factorial = 91^(2^k:ℕ)*a ∨
      a = 91^(2^k:ℕ)*m.factorial := by unfold Table.Scale T at f; exact_mod_cast f
  rcases b with b|b
  · exact (by decide : ¬2 ∣ 91) (Nat.prime_two.dvd_of_dvd_pow
      (show 2 ∣ 91^(2^k:ℕ) by rw [b]; exact dvd_mul_of_dvd_right ev _))
  rcases g with rfl|rfl
  · have atom : Atom i := by simpa [Atom] using wi
    rcases b with b|b
    · obtain ⟨rfl,z⟩ := short hk b
      have one : Atom 1 := by simpa [Atom] using one_digit_one
      apply no_sum atom one
      refine ⟨↑(2^k:ℕ),by positivity,?_⟩
      rw [abs_of_pos (by positivity),zpow_natCast]
      exact_mod_cast z
    · have z := (short hk b).2
      apply no_one atom
      refine ⟨↑(2^k:ℕ),by positivity,?_⟩
      rw [Nat.abs_cast,zpow_natCast]
      exact_mod_cast z
  exact b.elim (Ratio.fact_der hk (by omega)) (Ratio.der_fact hk)

end ThreeFours.NinetyOne.Unary
