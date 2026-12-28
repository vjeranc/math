import Math.ThreeFours.Last
import Math.ThreeFours.TargetScale
import Math.ThreeFours.TwoDigit

set_option autoImplicit false

/-! ## The last binary operation, up to signs and square roots -/

namespace ThreeFours

/-- Orbit of 16 under squaring modulo 22. -/
def Cycle (a : ℕ) : Prop := a = 16 ∨ a = 14 ∨ a = 20 ∨ a = 4

instance (a : ℕ) : Decidable (Cycle a) := by unfold Cycle; infer_instance

structure Target (n : ℕ) : Prop where
  separated : Separated n
  large : 444 < n
  three : ¬3 ∣ n
  cycle : Cycle (n%22)

theorem Target.sq {n : ℕ} (h : Target n) : Target (n^2) := by
  refine ⟨h.separated.pow (by decide), h.large.trans_le (Nat.le_self_pow (by decide) _),
    fun d => h.three ((show Nat.Prime 3 by decide).dvd_of_dvd_pow d), ?_⟩
  rw [Nat.pow_mod]
  rcases h.cycle with h|h|h|h <;> rw [h] <;> decide

theorem Target.pow_two {n : ℕ} (h : Target n) (k : ℕ) : Target (n^(2^k)) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ, pow_mul]; exact ih.sq

theorem Target.not_fact {n : ℕ} (h : Target n) (m : ℕ) : m.factorial ≠ n := by
  intro e
  have large := h.large
  by_cases hm : 3 ≤ m
  · exact h.three (e ▸ Nat.dvd_factorial (by decide) hm)
  · have := Nat.factorial_le (show m ≤ 2 by omega)
    rw [show Nat.factorial 2 = 2 by decide] at this
    omega

/-- No derangement number lands on the four-cycle, regardless of its input. -/
theorem Target.not_der {n : ℕ} (h : Target n) (m : ℕ) : numDerangements m ≠ n := by
  intro e
  have avoid : ∀ r : Fin 22, ¬ Cycle (derMod 22 r.val) := by decide +kernel
  have hn := h.cycle
  rw [← e, der_period 22 m (by decide) (by decide)] at hn
  exact avoid ⟨m%22, by omega⟩ hn

theorem extract {i : ℕ} {z : ℝ} (h : Writes i z) :
    i = 3 → ∀ {n : ℕ}, Target n → |z| = n → AtTop n := by
  intro hi n hn e
  cases h.ending (n:=n) hi 0 (by simpa using e) with
  | literal l u =>
    have large := hn.large
    have := l.eq_444_of_dyadic_power (by omega) u
    omega
  | @fact k m _ u => exact ((hn.pow_two k).not_fact m u).elim
  | @der k m _ u => exact ((hn.pow_two k).not_der m u).elim
  | binary top => exact top

end ThreeFours

/-! Clearing rational powers of roots of factorials and derangements. -/
namespace ThreeFours

/-- Satisfied by the target family with coefficient 1000. Also allows a
single factor of 59, by taking the coefficient to be zero. -/
def Primitive (n : ℕ) : Prop :=
  ∃ c : ℕ, n.factorization 59 = c * n.factorization 2 + 1

theorem primitive_of_shape {n L c : ℕ} (h : n.factorization 2 = L)
    (g : n.factorization 59 = c * L + 1) : Primitive n := ⟨c, by rwa [h]⟩

private def PowerResidue (r : ℕ) := Cycle r ∨ r = 12

private instance (r : ℕ) : Decidable (PowerResidue r) := by
  unfold PowerResidue
  infer_instance

private theorem residue_pow {n : ℕ} (h : Target n) {k : ℕ} (hk : 0 < k) :
    PowerResidue (n^k % 22) := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one]; exact Or.inl h.cycle
  | succ k _ ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with (a|a|a|a)|a <;> rcases h.cycle with b|b|b|b <;> rw [a,b] <;> decide

/-- Even arbitrary positive powers of a target cannot be factorials
or derangements. Only one more residue occurs, namely 12 modulo 22. -/
theorem Target.not_power {n : ℕ} (h : Target n) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    m.factorial ≠ n^k ∧ numDerangements m ≠ n^k := by
  constructor
  · intro e
    by_cases hm : 3 ≤ m
    · have h3 : 3 ∣ n^k := e ▸ Nat.dvd_factorial (by decide) hm
      exact h.three ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h3)
    · have hf := Nat.factorial_le (show m ≤ 2 by omega)
      rw [show Nat.factorial 2 = 2 by decide] at hf
      have := h.large.trans_le (Nat.le_self_pow hk.ne' _)
      omega
  · intro e
    have avoid : ∀ r : Fin 22, ¬ PowerResidue (derMod 22 r.val) := by decide +kernel
    have hn := residue_pow h hk
    rw [← e, der_period 22 m (by decide) (by decide)] at hn
    exact avoid ⟨m%22, by omega⟩ hn

end ThreeFours

/-! ## A family of target integers -/

/-! The Chinese remainder family. The packed residue is only
a witness. Lean checks the defining formula at each of the 132 moduli. -/
namespace ThreeFours.Family

def tests : List ℕ := [
  7, 11, 13, 17, 19, 23, 31, 37, 41, 43, 53, 61,
  67, 71, 73, 79, 83, 97, 101, 103, 109, 113, 127, 131,
  149, 151, 191, 193, 199, 223, 229, 239, 241, 257, 271, 293,
  307, 311, 313, 331, 337, 353, 373, 397, 401, 409, 433, 449,
  457, 463, 541, 571, 577, 617, 647, 661, 701, 733, 757, 769,
  877, 881, 911, 919, 937, 991, 1087, 1091, 1123, 1153, 1259, 1301,
  1321, 1327, 1429, 1483, 1489, 1511, 1559, 1601, 1709, 1753, 1777, 1861,
  1987, 2113, 2161, 2357, 2381, 2731, 3271, 3331, 3361, 3673, 3701, 4637,
  5297, 5851, 6101, 6121, 6301, 7069, 7561, 8009, 8209, 8779, 8807, 9521,
  9769, 9811, 9929, 11071, 11471, 11779, 11971, 12289, 13567, 16787, 16927, 17317,
  17443, 17551, 17921, 17959, 18041, 18353, 18481, 18701, 18911, 19009, 23801, 25943]

def modulus : ℕ := tests.prod

def residue (p : ℕ) : ℕ :=
  (2 + p/5) ^ ((p - 1) / Nat.gcd (p - 1) (2^24 - 1)) % p

private def packed : ℕ :=
  170755833096207223186373628785290386448754528879303129256809934987536331135973959003838334097025322799625109632343363949067656821892599853515285020528204416950113585634849379539075610622226059660742740857248521532543875716856523985995732607345950345727954714548966607017105335066766351706596968822825701148402493260584277547104228280500992571843548080706956151961293118722017016251999018250810481

private def squareMod (p x : ℕ) : ℕ → ℕ
  | 0 => x % p
  | k+1 => (squareMod p x k)^2 % p

set_option maxHeartbeats 2000000 in
private theorem checked : tests.all (fun p =>
    packed % p == residue p && residue p != 0 &&
    squareMod p (residue p) 24 == residue p) = true := by
  decide +kernel

private theorem packed_spec {p : ℕ} (h : p ∈ tests) :
    packed % p = residue p ∧ residue p ≠ 0 ∧ squareMod p (residue p) 24 = residue p := by
  have hh := List.all_eq_true.mp checked p h
  simpa only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] using hh

def scale (L : ℕ) := 2^L * 59^(1000*L+1)

private theorem coprime (L : ℕ) : (scale L * 354).Coprime modulus :=
  ((Nat.Coprime.pow_left L (show Nat.Coprime 2 modulus by decide +kernel)).mul_left
    (Nat.Coprime.pow_left _ (show Nat.Coprime 59 modulus by decide +kernel))).mul_left
      (by decide +kernel)

/-- Solve directly for the integer, imposing the condition on its multiplier
by requiring equality with the scale modulo 354 times the scale. -/
def N (L : ℕ) : ℕ := Nat.chineseRemainder (coprime L) (scale L) packed

theorem multiplier (L : ℕ) : ∃ c : ℕ, 0 < c ∧ c < 354 * modulus ∧
    c % 354 = 1 ∧ N L = scale L * c := by
  have hs : 0 < scale L := by unfold scale; positivity
  have h : N L ≡ scale L [MOD scale L * 354] :=
    (Nat.chineseRemainder (coprime L) (scale L) packed).property.1
  obtain ⟨c,eq⟩ := (h.dvd_iff (dvd_mul_right (scale L) 354)).mpr (dvd_refl _)
  have hc : c ≡ 1 [MOD 354] := Nat.ModEq.mul_left_cancel' hs.ne' (by
    simpa only [mul_one, ← eq] using h)
  have hr : c % 354 = 1 := hc
  refine ⟨c,by omega,?_,hr,eq⟩
  apply Nat.lt_of_mul_lt_mul_left (a := scale L)
  rw [← eq, ← mul_assoc]
  exact Nat.chineseRemainder_lt_mul (coprime L) (scale L) packed (by positivity)
    (by decide +kernel)

theorem at_test (L : ℕ) {p : ℕ} (h : p ∈ tests) :
    N L % p = residue p ∧ residue p ≠ 0 := by
  have he : N L ≡ packed [MOD modulus] :=
    (Nat.chineseRemainder (coprime L) (scale L) packed).property.2
  have hr : N L % p = packed % p := he.of_dvd (List.dvd_prod h)
  exact ⟨hr.trans (packed_spec h).1,(packed_spec h).2.1⟩

theorem grows (L : ℕ) : L < N L := by
  obtain ⟨c,hc,_,_,e⟩ := multiplier L
  rw [e,scale]
  exact Nat.lt_two_pow_self.trans_le
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hc))

theorem valuations (L : ℕ) :
    (N L).factorization 2 = L ∧ (N L).factorization 59 = 1000*L+1 := by
  obtain ⟨c,hc,_,hr,e⟩ := multiplier L
  have nc : ¬2 ∣ c := by omega
  have nd : ¬59 ∣ c := by omega
  rw [e,scale,Nat.factorization_mul (by positivity) hc.ne',
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    (show Nat.Prime 2 by decide).factorization_self,
    (show Nat.Prime 59 by decide).factorization_self,
    Nat.factorization_eq_zero_of_not_dvd nc,Nat.factorization_eq_zero_of_not_dvd nd,
    Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ 59 by decide),
    Nat.factorization_eq_zero_of_not_dvd (show ¬59 ∣ 2 by decide),mul_zero,mul_one,
    add_zero,zero_add,and_self]

theorem primitive (L : ℕ) : Primitive (N L) :=
  primitive_of_shape (valuations L).1 (valuations L).2

theorem target {L : ℕ} (h : 0 < L) : Target (N L) := by
  obtain ⟨c,hc,_,hr,e⟩ := multiplier L
  have h2 : 2 ∣ N L := by
    rw [e,scale]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 h.ne') _) _
  have h11 : N L % 11 = 5 :=
    (at_test L (p := 11) (by decide)).1.trans (by decide +kernel)
  have h199 : N L % 199 = 162 :=
    (at_test L (p := 199) (by decide)).1.trans (by decide +kernel)
  constructor
  · refine ⟨?_,by omega⟩
    rw [e,scale]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 59 (by omega)) _) _
  · rw [e,scale,mul_comm (2^L)]
    have hb : 59^2 ≤ 59^(1000*L+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (show 444 < 59^2 by decide).trans_le (hb.trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hc)))
  · rw [e,scale]
    have prime : Nat.Prime 3 := by decide
    apply prime.coprime_iff_not_dvd.mp
    exact ((Nat.Coprime.pow_right _ (show Nat.Coprime 3 2 by decide)).mul_right
      (Nat.Coprime.pow_right _ (show Nat.Coprime 3 59 by decide))).mul_right
        (prime.coprime_iff_not_dvd.mpr (by omega))
  · exact Or.inl (by omega)

end ThreeFours.Family

/-! ## The valuation profile of one-digit values -/

/-! A joint abstract domain for the two valuations. Equal 199-adic
levels force equal 59-adic levels, including after any number of
subfactorials on a one-digit expression. -/
namespace ThreeFours.QDomain
open Nat
local instance ql59 : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance ql199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩

abbrev p (x : ℚ) : ℤ := padicValRat 199 x
abbrev r (x : ℚ) : ℤ := padicValRat 59 x

inductive Level : ℤ → ℤ → Prop where
  | low : Level 0 0
  | high {a : ℕ} : Writes 1 a → 265 ≤ a →
      Level (f199 a) (padicValNat 59 a.factorial)

private theorem nat_level {n : ℕ} (w : Writes 1 n) :
    Level (n.factorization 199) (padicValNat 59 n) ∧
      20 * padicValNat 59 n ≤ padicValNat 2 n := by
  by_cases hp : n.factorization 199 ≠ 0 ∨ padicValNat 59 n ≠ 0
  · obtain ⟨a,i,wa,ha,f,g,h⟩ := Cancel.orbit w hp
    rw [f,g,h]
    have hi : padicValNat 2 a.factorial ≤ padicValNat 2 ((Cancel.hop^[i]) a.factorial) :=
      (Cancel.hop_strict ha).monotone (Nat.zero_le i)
    have := Cancel.fact2 a
    have k := Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 59) a
    rw [Nat.factorization_def _ (by decide : Nat.Prime 59)] at k
    exact ⟨.high wa ha,by omega⟩
  push Not at hp
  rw [hp.1,hp.2]
  exact ⟨Level.low,by omega⟩

theorem val_abs (l : ℕ) (x : ℚ) : padicValRat l |x| = padicValRat l x := by
  rcases abs_choice x with e|e <;> simp [e,padicValRat.neg]

theorem profile {x : ℚ} (w : Atom x) : Level (p x) (r x) ∧ 20*r x ≤ padicValRat 2 x := by
  unfold p r
  rw [← val_abs 199,← val_abs 59,← val_abs 2]
  rcases magnitude w with ⟨n,wn,e⟩|e|e|e
  · rw [e,padicValRat.of_nat,padicValRat.of_nat,padicValRat.of_nat,← Nat.factorization_def _ (by norm_num : Nat.Prime 199)]
    exact ⟨(nat_level wn).1, by exact_mod_cast (nat_level wn).2⟩
  all_goals
    rw [e]
    exact ⟨by convert Level.low using 1 <;> decide +kernel, by decide +kernel⟩

theorem level {x : ℚ} (w : Atom x) : Level (p x) (r x) := (profile w).1

theorem two_large {x : ℚ} (w : Atom x) : 20 * r x ≤ padicValRat 2 x := (profile w).2

namespace Level
variable {a b c d : ℤ}

theorem nonneg (h : Level a b) : 0 ≤ a ∧ 0 ≤ b := by cases h <;> omega

/-- Equal first coordinates give equal second coordinates.
Otherwise the order is the same at both primes and the first coordinate more than doubles. -/
theorem compare_levels (x : Level a b) (y : Level c d) :
    (a = c ∧ b = d) ∨ (2*a < c ∧ b < d) ∨ (2*c < a ∧ d < b) := by
  have pos (i : ℕ) (hi : 265 ≤ i) : 0 < f199 i ∧ 0 < padicValNat 59 i.factorial := by
    have := f199_bounds i
    rw [← padicValNat_mul_div_factorial i,padicValNat_factorial_mul]
    omega
  cases x with
  | low =>
    cases y with
    | low => exact .inl ⟨rfl,rfl⟩
    | @high i _ hi => have := pos i hi; omega
  | @high i wi hi =>
    cases y with
    | low => have := pos i hi; omega
    | @high j wj hj =>
      rcases lt_trichotomy i j with l|rfl|l
      · have := seed_gap wi wj hi l; omega
      · exact .inl ⟨rfl,rfl⟩
      · have := seed_gap wj wi hj l; omega

theorem sparse (x : Level a b) (y : Level c d) (lt : a < c) : 2*a < c := by
  have := x.compare_levels y; have := x.nonneg; omega

theorem unique (x : Level a b) (y : Level c d) (eq : a = c) : b = d := by
  have := x.compare_levels y; have := x.nonneg; omega

theorem strict (x : Level a b) (y : Level c d) (lt : a < c) : b < d := by
  have := x.compare_levels y; have := x.nonneg; omega

theorem zero (x : Level a b) (e : a = 0) : b = 0 := x.unique low e

theorem split {e f : ℤ} (x : Level a b) (y : Level c d) (z : Level e f)
    (eq : a + c = e) : b + d = f := by
  rcases (x.nonneg.1).eq_or_lt with h|h
  · have := x.zero h.symm
    have := y.unique z (by omega)
    omega
  rcases (y.nonneg.1).eq_or_lt with g|g
  · have := y.zero g.symm
    have := x.unique z (by omega)
    omega
  have := x.sparse z (by omega)
  have := y.sparse z (by omega)
  omega

end Level

end ThreeFours.QDomain

/-! Backward interpretation of the rational square-root and power rules.
The target multiplicity is an integer linear form in two valuations. -/
namespace ThreeFours.QDomain
local instance qh59 : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance qh199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩

def weight (c : ℕ) (x : ℚ) : ℤ := r x - c * padicValRat 2 x

theorem weight_pow (c : ℕ) (x : ℚ) (m : ℤ) :
    weight c (x^m) = m * weight c x := by
  unfold weight r
  rw [padicValRat.zpow,padicValRat.zpow]
  ring

structure Test (n : ℕ) extends Target n where
  primitive : Primitive n
  bits : 512 ∣ n
  high : 4 ≤ padicValNat 59 n

theorem family_test {L : ℕ} (h : 9 ≤ L) : Test (Family.N L) := by
  refine ⟨Family.target (by omega),Family.primitive L,?_,?_⟩
  case refine_2 =>
    rw [← Nat.factorization_def _ (by decide : Nat.Prime 59),(Family.valuations L).2]
    omega
  obtain ⟨u,_,_,_,e⟩ := Family.multiplier L
  rw [e,Family.scale]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h) _) _

variable {n : ℕ} {x y z : ℚ}

theorem Test.unit_weight (t : Test n) : ∃ c : ℕ, weight c n = 1 := by
  obtain ⟨c,hc⟩ := t.primitive
  use c
  unfold weight r
  rw [padicValRat.of_nat,padicValRat.of_nat,
    ← Nat.factorization_def _ (by decide : Nat.Prime 59),← Nat.factorization_def _ Nat.prime_two,hc]
  push_cast
  ring

/-- The family uses the weight v₅₉ − c v₂. The other tests on a target
are independent of this choice of coordinate. -/
noncomputable def Test.targetScale (t : Test n) : TargetScale n where
  large := by have := t.large; omega
  w := weight t.unit_weight.choose
  mul := by
    intro x y hx hy
    unfold weight r
    rw [padicValRat.mul hx.ne' hy.ne',padicValRat.mul hx.ne' hy.ne']
    ring
  pow := weight_pow _
  unit := t.unit_weight.choose_spec

theorem Hit.ne (h : Hit n x) (t : Test n) : x ≠ 0 := by
  obtain ⟨k,_,e⟩ := h
  exact abs_ne_zero.mp (e.trans_ne (zpow_ne_zero _ (by exact_mod_cast t.separated.ne_zero)))

theorem Hit.values (h : Hit n x) (t : Test n) : p x = 0 ∧ r x ≠ 0 := by
  obtain ⟨k,hk,e⟩ := h
  have pos : padicValNat 59 n ≠ 0 :=
    (dvd_iff_padicValNat_ne_zero t.separated.ne_zero).mp t.separated.1
  unfold p r
  rw [← val_abs 199,← val_abs 59,e,padicValRat.zpow,padicValRat.zpow,
      padicValRat.of_nat,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd t.separated.2]
  exact ⟨by simp,mul_ne_zero hk (by exact_mod_cast pos)⟩

theorem Hit.not_level (h : Hit n x) (t : Test n) (l : Level (p x) (r x)) : False :=
  (h.values t).2 (l.zero (h.values t).1)

/-- Every rational base whose nonzero rational power is on the target
line already lies on that line. Negative powers include reciprocals. -/
theorem Hit.base (h : Hit n z) (t : Test n) (hx : 0 < x) (hz : 0 ≤ z)
    (e : z^y.den = x^y.num) : Hit n x :=
  t.targetScale.base h hx hz e

theorem Hit.positive_or_inverse (h : Hit n x) :
    ∃ k : ℕ, 0 < k ∧ (|x| = (n:ℚ)^k ∨ |x| = ((n:ℚ)^k)⁻¹) := by
  obtain ⟨m,hm,e⟩ := h
  cases m with
  | ofNat k => exact ⟨k,Nat.pos_of_ne_zero (fun e => hm (by rw [e]; rfl)),Or.inl (by simpa using e)⟩
  | negSucc k => exact ⟨k+1,by omega,Or.inr (by rwa [zpow_negSucc] at e)⟩

/-- If the magnitude is at least 1/M with M smaller than the target,
a negative power is impossible. -/
theorem Hit.forward (h : Hit n x) {M : ℚ} (hm : M < n) (lo : 1 ≤ M*|x|) :
    ∃ k : ℕ, 0 < k ∧ |x| = (n:ℚ)^k := by
  obtain ⟨k,hk,eq|eq⟩ := h.positive_or_inverse
  · exact ⟨k,hk,eq⟩
  have high : M < (n:ℚ)^k := hm.trans_le (by exact_mod_cast Nat.le_self_pow hk.ne' n)
  have pos : 0 < M := pos_of_mul_pos_left (by linarith : 0 < M*|x|) (abs_nonneg _)
  rw [eq,← div_eq_mul_inv,le_div_iff₀ (pos.trans high),one_mul] at lo
  exact (high.not_ge lo).elim

theorem Hit.integral (h : Hit n x) (t : Test n) (hz : ∃ z : ℤ, 45*x = z) :
    ∃ k : ℕ, 0 < k ∧ |x| = (n:ℚ)^k := by
  apply h.forward (M:=45) (by exact_mod_cast (show 45 < n by have := t.large; omega))
  obtain ⟨z,e⟩ := hz
  have nz : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at e
    exact h.ne t ((mul_eq_zero.mp e).resolve_left (by decide))
  rw [← abs_of_pos (by decide : (0:ℚ) < 45),← abs_mul,e,← Int.cast_abs]
  exact_mod_cast Int.one_le_abs nz

end ThreeFours.QDomain

namespace ThreeFours.QDomain
local instance qpair59 : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance qpair199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
variable {n : ℕ} {x y z : ℚ}

theorem Hit.sum (h : Hit n (x+y)) (t : Test n) (a : Atom x) (b : Atom y) :
    False := by
  obtain ⟨z,e,u,v⟩ := (residue a).add (residue b)
  obtain ⟨k,hk,hx⟩ := h.integral t ⟨z,e⟩
  have high : 512 ∣ n^k := dvd_trans t.bits (dvd_pow_self _ hk.ne')
  have unit : ¬3 ∣ n^k := fun d => t.three ((by decide : Nat.Prime 3).dvd_of_dvd_pow d)
  have he : z.natAbs = 45*(n^k) := by
    have g := congrArg abs e
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℚ) < 45),hx,← Int.cast_abs] at g
    rw [← Int.natCast_natAbs] at g
    exact_mod_cast g.symm
  omega

theorem Hit.unary {m : ℕ} (h : Hit n m) (hn : 1 < n) :
    ∃ k : ℕ, 0 < k ∧ m = n^k := by
  have pos : 0 < (n:ℚ) := by exact_mod_cast zero_lt_one.trans hn
  have hm : 0 < m := by
    obtain ⟨k,_,e⟩ := h
    rw [Nat.abs_cast] at e
    exact_mod_cast (show (0:ℚ) < m by rw [e]; positivity)
  obtain ⟨k,hk,e⟩ := h.forward (M:=1) (by exact_mod_cast hn) (by
    rw [one_mul,Nat.abs_cast]; exact_mod_cast hm)
  rw [Nat.abs_cast] at e
  exact ⟨k,hk,by exact_mod_cast e⟩

/-- Among all literals, only 444 lies above 45. -/
theorem Hit.literal {i : ℕ} (h : Hit n x) (hn : 45 < n) (exc : n ≠ 444)
    (l : Literal i x) : False := by
  have bounds : (1:ℝ) ≤ 45*|(x:ℝ)| ∧ (|(x:ℝ)| ≤ 45 ∨ |(x:ℝ)| = 444) := by
    rcases l with ⟨_,u|u|u⟩|⟨_,u|u|u|u|u⟩|⟨_,u|u|u|u|u|u|u⟩ <;> rw [u] <;> norm_num
  rw [← Rat.cast_abs] at bounds
  obtain ⟨k,hk,e⟩ := h.forward (M:=45) (by exact_mod_cast hn) (by exact_mod_cast bounds.1)
  rw [e] at bounds
  have g : n^k ≤ 45 ∨ n^k = 444 := by exact_mod_cast bounds.2
  have := Nat.le_self_pow hk.ne' n
  by_cases f : k = 1
  · rw [f,pow_one] at g; omega
  have a : 45^2 ≤ n^k := (Nat.pow_le_pow_left hn.le _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  omega

end ThreeFours.QDomain

/-! The three-digit backward transfer. The sole unbounded exponent
remaining at the outside is a power of two recording the root depth. -/
namespace ThreeFours.QDomain
variable {i j n : ℕ} {x y u : ℚ}

theorem Outer.hit (h : Outer n u) : Hit n u := by
  obtain ⟨k,e⟩ := h
  exact ⟨↑(2^k:ℕ),by positivity,by rw [zpow_natCast,e]⟩

theorem Join.ne (j : Join n x y) (t : Test n) : x ≠ 0 ∧ y ≠ 0 := by
  constructor <;> rintro rfl <;> rcases j with h|h|h <;> exact h.hit.ne t (by simp)

end ThreeFours.QDomain

namespace ThreeFours.QDomain
open Nat
variable {u : ℚ}

theorem lit_two (h : Literal 2 u) :
    u = 44 ∨ u = 22/5 ∨ u = 11/25 ∨ u = 40/9 ∨ u = 4/9 := by
  rcases h with ⟨g,_⟩|⟨_,e⟩|⟨g,_⟩
  · omega
  · rcases e with g|g|g|g|g
    · left; apply Rat.cast_injective (α := ℝ); push_cast; exact g
    · right; left; apply Rat.cast_injective (α := ℝ); push_cast; exact g
    · right; right; left; apply Rat.cast_injective (α := ℝ); push_cast; exact g
    · right; right; right; left; apply Rat.cast_injective (α := ℝ); push_cast; exact g
    · right; right; right; right; apply Rat.cast_injective (α := ℝ); push_cast; exact g
  · omega

end ThreeFours.QDomain
