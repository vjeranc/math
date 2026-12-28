import Math.ThreeFours.SingleDigit
import Math.ThreeFours.Exclusion

namespace ThreeFours.Batch
open QDomain QDomain.Checks QDomain.Depth SingleDigit Cancel
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩

/-- Each extra pair of derangements costs one unit of 2-adic valuation
and multiplies the integer by more than 10^18. -/
theorem grow {a : ℕ} (ha : 265 ≤ a) (j d : ℕ) :
    1000000000000000001^d * path a j ≤ path a (j+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step {t : ℕ} (l : 265 ≤ t) : 1000000000000000001*t ≤ numDerangements t := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      have b := (der_bounds (n:=u+1) (by omega)).1
      rw [Nat.factorial_succ] at b
      have z := Nat.mul_le_mul_left (u+1) (Nat.factorial_le (show 21 ≤ u by omega))
      change (u+1)*51090942171709440000 ≤ (u+1)*u.factorial at z
      change 1000000000000000001*(u+1) ≤ numDerangements (u+1)
      omega
    have l := (path_big ha (j+d)).1
    have b := step l
    have c := (UnaryPair.bounds (m:=numDerangements (path a (j+d))) (.inr rfl) (by omega)).2.2
    rw [pow_succ',mul_assoc, ← Nat.add_assoc,
      show path a (j+d+1) = hop (path a (j+d)) from Function.iterate_succ_apply' ..]
    exact (Nat.mul_le_mul_left _ ih).trans (b.trans c.le)


local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- A quotient of high points cannot be a positive power of any
    target between 2 and two million. Comparing 7 and 199 handles
    targets which are themselves multiples of 199. -/
theorem noHigh {n d : ℕ} (hn : 1 < n) (hd : 0 < d) (hiN : n ≤ 2000000)
    {X Y : ℚ} (x : 0 < X ∧ Atom X) (y : 0 < Y ∧ Atom Y)
    (hi : 0 < p Y) (e : X = (n:ℚ)^d * Y) : False := by
  have np : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  have pe : p X = (d:ℤ)*padicValNat 199 n + p Y := by
    unfold p
    rw [e,padicValRat.mul (pow_pos np d).ne' y.1.ne',padicValRat.pow,padicValRat.of_nat]
  have px : p Y ≤ p X := by rw [pe]; exact le_add_of_nonneg_left (by positivity)
  obtain ⟨a,i,ra⟩ := ray x (by omega)
  obtain ⟨b,j,rb⟩ := ray y hi
  have pok : p X = p Y := by
    by_contra hp
    have big : p Y < p X := lt_of_le_of_ne px (Ne.symm hp)
    rw [ra.values.1,rb.values.1] at big
    have lt : b < a := by
      rcases lt_trichotomy b a with h|h|h
      · exact h
      · subst b; omega
      have := seed_gap ra.base.1 rb.base.1 ra.base.2 h
      omega
    have ua : padicValNat 7 n ≤ 7 := by
      by_contra! h
      have dv := (padicValNat_dvd_iff_le (p:=7) (n:=8) (by omega : n ≠ 0)).mpr h
      have := Nat.le_of_dvd (by omega : 0 < n) dv
      norm_num at this
      omega
    have l : (d:ℤ) ≤ p X - p Y := by
      have pos : 0 < padicValNat 199 n := by
        by_contra! z
        rw [show padicValNat 199 n = 0 by omega,Int.ofNat_zero,mul_zero,zero_add] at pe
        contradiction
      rw [pe,add_sub_cancel_right]
      exact le_mul_of_one_le_right (by positivity) (by omega)
    rw [ra.values.1,rb.values.1] at l
    have ve := congrArg (padicValRat 7) e
    rw [padicValRat.mul (pow_pos np d).ne' y.1.ne',padicValRat.pow,padicValRat.of_nat,
       ra.values.2.2.1,rb.values.2.2.1] at ve
    have lim := mul_le_mul_of_nonneg_left (show (padicValNat 7 n:ℤ) ≤ 7 by omega)
        (Int.natCast_nonneg d)
    have gap := digit_gap ra.base.1 rb.base.1 ra.base.2 lt
    have aa := ra.base.2
    have := v_bounds 7 a (by decide)
    have := v_bounds 7 b (by decide)
    have := (credit ra.base).2
    omega
  obtain rfl := eq_of_P ra rb pok
  have big : 1 < (n:ℚ)^d := one_lt_pow₀ (by exact_mod_cast hn) hd.ne'
  have higher : Y < X := by rw [e]; nlinarith [y.1]
  rw [ra.eq,rb.eq] at higher
  have ji := (path_inc ra.base.2).lt_iff_lt.mp (show path a j < path a i by exact_mod_cast higher)
  have ve := congrArg (padicValRat 2) e
  rw [padicValRat.mul (pow_pos np d).ne' y.1.ne',padicValRat.pow,padicValRat.of_nat,
    ra.values.2.2.2.2.1,rb.values.2.2.2.2.1] at ve
  have ev : 0 < padicValNat 2 n := by
    by_contra! h
    rw [show padicValNat 2 n = 0 by omega,Int.ofNat_zero,mul_zero] at ve
    omega
  have l : (d:ℤ) ≤ d * (padicValNat 2 n:ℤ) :=
    le_mul_of_one_le_right (by positivity) (by omega)
  have lower := (grow ra.base.2 j d).trans ((path_inc ra.base.2).monotone (show j+d ≤ i by omega))
  rw [ra.eq,rb.eq] at e
  have eq : path a i = n^d * path a j := by exact_mod_cast e
  have strict := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (show n < 1000000000000000001 by omega) hd.ne')
    (show 0 < path a j by have := (path_big ra.base.2 j).1; omega)
  exact strict.not_ge (eq ▸ lower : 1000000000000000001^d * path a j ≤ n^d * path a j)

variable {n k : ℕ}

theorem noLiteral (hn : 14 ≤ n) (ne : n ≠ 44) {x : ℚ} (w : Literal 2 x)
    (e : |x| = (n:ℚ)^(2^k:ℕ)) : False := by
  have l : (14:ℚ) ≤ n := by exact_mod_cast hn
  have u : |x| ≤ 44 := by
    rcases lit_two w with rfl|rfl|rfl|rfl|rfl <;> norm_num
  cases k with
  | zero =>
    simp only [pow_zero,pow_one] at e
    have ne' : (n:ℚ) ≠ 44 := by exact_mod_cast ne
    rcases lit_two w with rfl|rfl|rfl|rfl|rfl <;> norm_num at e <;> first | exact ne' e.symm | linarith
  | succ k =>
    have t : (2:ℕ) ≤ 2^(k+1) := by have := Nat.lt_two_pow_self (n:=k+1); omega
    rw [e] at u
    nlinarith [pow_le_pow_right₀ (show (1:ℚ) ≤ n by linarith) t]

def unarySet : List ℕ := [24,44,120,265,720,1854,5040,14833,40320,133496,362880,1334961]

def derPair : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | j+1 => let d := derPair j; (d.2, (j+1)*(d.1+d.2))

theorem derPair_eq (j : ℕ) :
    derPair j = (numDerangements j,numDerangements (j+1)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [derPair,ih]; rfl

theorem leafCheck : ∀ i : Fin 16,
    let f := i.val.factorial
    let a := (derPair i.val).1
    (f < 14 ∨ 2000000 < f ∨ f ∈ unarySet) ∧
    (a < 14 ∨ 2000000 < a ∨ a ∈ unarySet) ∧
    (a.sqrt ^ 2 ≠ a ∨ a.sqrt < 14 ∨ 2000000 < a.sqrt ∨ a.sqrt ∈ unarySet) := by
  decide +kernel

theorem noLeaves (lo : 14 ≤ n) (hi : n ≤ 2000000) (h : n ∉ unarySet) (m : ℕ) :
    n ≠ m.factorial ∧ n ≠ numDerangements m ∧ n^2 ≠ numDerangements m := by
  by_cases hm : m < 16
  · have c := leafCheck ⟨m,hm⟩
    simp only [derPair_eq] at c
    refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
    · rw [← e] at c
      rcases c.1 with h|h|h <;> first | contradiction | omega
    · rw [← e] at c
      rcases c.2.1 with h|h|h <;> first | contradiction | omega
    · have q : Nat.sqrt (n^2) = n := (Nat.eq_sqrt'.mpr ⟨le_rfl,by nlinarith⟩).symm
      rw [← e,q] at c
      rcases c.2.2 with h|h|h|h <;> first | contradiction | omega
  have a := Nat.factorial_le (show 16 ≤ m by omega)
  change 20922789888000 ≤ m.factorial at a
  have b := (der_bounds (n:=m) (by omega)).1
  have := Nat.pow_le_pow_left hi 2
  omega

theorem noFact (lo : 14 ≤ n) (hi : n ≤ 2000000) (h : n ∉ unarySet) (m : ℕ)
    (e : (m.factorial:ℚ) = (n:ℚ)^(2^k:ℕ)) : False := by
  have eq : m.factorial = n^(2^k:ℕ) := by exact_mod_cast e
  cases k with
  | zero => exact (noLeaves lo hi h m).1 (by simpa using eq.symm)
  | succ k =>
    have t : n ≤ m.factorial := by rw [eq]; exact Nat.le_self_pow (by positivity) _
    have b : 2 ≤ m := by
      by_contra! h
      interval_cases m <;> norm_num at t <;> omega
    exact factorial_not_square b ⟨n^(2^k:ℕ),by rw [eq,pow_succ,pow_mul,sq]⟩

theorem noDer (lo : 14 ≤ n) (hi : n ≤ 2000000) (h : n ∉ unarySet) (m : ℕ)
    (e : (numDerangements m:ℚ) = (n:ℚ)^(2^k:ℕ)) : False := by
  have pos : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  rcases Der.depths pos e.symm with u|⟨u,_⟩
  · exact (noLeaves lo hi h m).2.1 (by exact_mod_cast u)
  exact (noLeaves lo hi h m).2.2 (by exact_mod_cast u)

#print axioms noHigh
end ThreeFours.Batch
