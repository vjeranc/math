import Math.Shared.RealFours
import Math.Shared.Derangements

set_option autoImplicit false

/-! ## Structure of a one-digit expression -/

/-! Integer unary chains and the two-prime obstruction. -/
namespace ThreeFours

open Nat

/-- Bertrand's postulate supplies an exponent equal to one. -/
theorem prime_once {n : ℕ} (hn : 2 ≤ n) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n.factorial.factorization p = 1 := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have h2 := hp.two_le
  have lg : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega)
    (by have : n < 2*p := by omega
        nlinarith)
  have dv : n / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have val : n.factorial.factorization p = 1 := by
    rw [Nat.factorization_factorial hp lg, show Finset.Ico 1 2 = {1} by decide]
    simpa using dv
  exact ⟨p,hp,by omega,val⟩

theorem factorial_not_square {n : ℕ} (hn : 2 ≤ n) : ¬ IsSquare n.factorial := by
  obtain ⟨p,_,_,val⟩ := prime_once hn
  rintro ⟨m, hm⟩
  rw [hm, ← sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at val
  omega

/-- All large even arguments on the one-digit orbit are 0 mod 8.
A square is impossible since D(n) is -2 modulo n-3. -/
theorem der_zero_mod_eight {n : ℕ} (hn : 8 ≤ n) (hr : n % 8 = 0) :
    ¬ IsSquare (numDerangements n) := by
  let b := n - 3
  have h5 : b % 8 = 5 := by dsimp [b]; omega
  have odd : Odd b := Nat.odd_iff.mpr (by omega)
  have hj : jacobiSym (-2) b = -1 := by
    rw [jacobiSym.at_neg_two odd, ZMod.χ₈'_nat_eq_if_mod_eight, Nat.odd_iff.mp odd, h5]
    decide
  have h := der_shift b b 3 (dvd_refl _)
  rw [show b + 3 = n by dsimp [b]; omega, odd.neg_one_pow,
    show numDerangements 3 = 2 by decide] at h
  rintro ⟨m,hm⟩
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨(m : ZMod b), ?_⟩
  rw [hm, Nat.cast_mul] at h
  rw [h]
  push_cast
  ring

/-- At odd arguments on this orbit, D(n) is -1 modulo n-2. -/
theorem der_one_mod_eight {n : ℕ} (hn : 8 ≤ n) (hr : n % 8 = 1) :
    ¬ IsSquare (numDerangements n) := by
  let b := n - 2
  have h3 : b % 4 = 3 := by dsimp [b]; omega
  have odd : Odd b := Nat.odd_iff.mpr (by omega)
  have hj : jacobiSym (-1) b = -1 := by
    rw [jacobiSym.at_neg_one odd, ZMod.χ₄_nat_three_mod_four h3]
  have h := der_shift b b 2 (dvd_refl _)
  rw [show b + 2 = n by dsimp [b]; omega, odd.neg_one_pow,
    show numDerangements 2 = 1 by decide] at h
  rintro ⟨m,hm⟩
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨(m : ZMod b), ?_⟩
  rw [hm, Nat.cast_mul] at h
  rw [h]
  simp

/-- We track both the residue and the parity by working modulo twice the prime.
These are finite invariant sets, not bounds on how many times D can be applied. -/
private def orbit59 : List ℕ :=
  [9, 12, 13, 16, 25, 28, 29, 30, 31, 34, 38, 42, 45, 50, 66, 73, 75, 86,
   87, 93, 102, 104]

private def orbit199 : List ℕ :=
  [19, 26, 27, 38, 39, 44, 57, 62, 64, 66, 78, 81, 97, 99, 100, 107, 109, 125,
   126, 133, 154, 166, 173, 183, 197, 202, 213, 226, 229, 230, 233, 238, 243,
   255, 262, 265, 268, 270, 278, 301, 302, 313, 314, 316, 322, 327, 337, 368,
   369, 370, 371, 383, 391, 392]

-- Unlike 59 and 199, 109 may divide a value from a small seed. We only
-- need the implication from 59 to 109 and four forbidden residues.
private def orbit109 : List ℕ :=
  [0, 1, 2, 3, 4, 6, 9, 12, 20, 23, 24, 44, 47, 61, 62, 65, 66, 70, 79, 80,
   97, 108, 109, 115, 116, 128, 132, 133, 135, 138, 139, 140, 146, 157, 169, 170,
   192, 209, 217]

private def Residues (a b c : ℕ) : Prop :=
  (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 1) ∨
  (a ∈ orbit59 ∧ b ∈ orbit199 ∧ c ∈ orbit109)

private instance (a b c : ℕ) : Decidable (Residues a b c) := by
  unfold Residues
  infer_instance

private theorem close59 : ∀ i ∈ orbit59, derMod 118 i ∈ orbit59 := by
  decide +kernel

private theorem close199 : ∀ i ∈ orbit199, derMod 398 i ∈ orbit199 := by
  decide +kernel

private theorem close109 : ∀ i ∈ orbit109, derMod 218 i ∈ orbit109 := by
  decide +kernel

private theorem sameDivisibility {n : ℕ} (h : Residues (n%118) (n%398) (n%218)) :
    59 ∣ n ↔ 199 ∣ n := by
  rcases h with ⟨a,b,_⟩ | ⟨a,b,_⟩ | ⟨a,b,_⟩
  · omega
  · omega
  · have hi : ∀ i ∈ orbit59, i % 59 ≠ 0 := by decide +kernel
    have hj : ∀ i ∈ orbit199, i % 199 ≠ 0 := by decide +kernel
    have := hi _ a
    have := hj _ b
    omega

private theorem nextResidues {a b c : ℕ} (h : Residues a b c) :
    Residues (derMod 118 a) (derMod 398 b) (derMod 218 c) := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨ha,hb,hc⟩
  · decide
  · decide
  · exact Or.inr (Or.inr ⟨close59 a ha, close199 b hb, close109 c hc⟩)

private def SmallNat (n : ℕ) : Prop :=
  n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 9 ∨ n = 24

private def Candidate (n : ℕ) : Prop :=
  SmallNat n ∨ (265 ≤ n ∧ (n%8=0 ∨ n%8=1) ∧ Residues (n%118) (n%398) (n%218))

private instance (n : ℕ) : Decidable (Candidate n) := by
  unfold Candidate SmallNat
  infer_instance

set_option maxHeartbeats 800000 in
private theorem candidate_fact {n : ℕ} (h : Candidate n) : Candidate n.factorial := by
  rcases h with h | ⟨h,_,_⟩
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num only [Nat.factorial] <;> decide +kernel
  have ha := Nat.dvd_factorial (show 0 < 8 by decide) (show 8 ≤ n by omega)
  have hb := Nat.dvd_factorial (show 0 < 118 by decide) (show 118 ≤ n by omega)
  have hc := Nat.dvd_factorial (show 0 < 199 by decide) (show 199 ≤ n by omega)
  have he := Nat.dvd_factorial (show 0 < 218 by decide) (show 218 ≤ n by omega)
  have hd := Nat.factorial_le (show 6 ≤ n by omega)
  rw [show Nat.factorial 6 = 720 by decide] at hd
  have hg : 398 ∣ n.factorial :=
    (show Nat.Coprime 2 199 by decide).mul_dvd_of_dvd_of_dvd
      (dvd_trans (by decide : 2 ∣ 8) ha) hc
  exact Or.inr ⟨le_trans (by decide : 265 ≤ 720) hd, Or.inl (Nat.mod_eq_zero_of_dvd ha),
    Or.inl ⟨Nat.mod_eq_zero_of_dvd hb,Nat.mod_eq_zero_of_dvd hg,Nat.mod_eq_zero_of_dvd he⟩⟩

private theorem der_lower {n : ℕ} (h : 6 ≤ n) : 265 ≤ numDerangements n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [numDerangements_add_two]
    nlinarith

private theorem candidate_der {n : ℕ} (h : Candidate n) :
    Candidate (numDerangements n) := by
  by_cases hn : n < 6
  · have : n < 5 := by unfold Candidate SmallNat at h; omega
    interval_cases n <;> decide +kernel
  right
  refine ⟨der_lower (by omega), ?_⟩
  rw [der_period 8 n (by decide) (by decide), der_period 118 n (by decide) (by decide),
      der_period 398 n (by decide) (by decide), der_period 218 n (by decide) (by decide)]
  rcases h with h | ⟨_,h8,hr⟩
  · have cases : n=6 ∨ n=9 ∨ n=24 := by unfold SmallNat at h; omega
    rcases cases with rfl|rfl|rfl <;> decide +kernel
  · refine ⟨?_, nextResidues hr⟩
    rcases h8 with h|h <;> rw [h] <;> decide

/-- A necessary condition on integer one-digit values. Its second clause
ensures that exact roots do not introduce new integer seeds. -/
def Block (n : ℕ) : Prop :=
  Candidate n ∧ (IsSquare n → n = 0 ∨ n = 1 ∨ n = 4 ∨ n = 9)

theorem Block.divisibility {n : ℕ} (h : Block n) : 59 ∣ n ↔ 199 ∣ n := by
  rcases h.1 with h | ⟨_,_,h⟩
  · unfold SmallNat at h
    omega
  · exact sameDivisibility h

theorem Block.dvd109 {n : ℕ} (h : Block n) (hd : 59 ∣ n) : 109 ∣ n := by
  rcases h.1 with h | ⟨_,_,⟨a,_,c⟩|⟨a,_,_⟩|⟨a,_,_⟩⟩
  · unfold SmallNat at h; omega
  · omega
  · omega
  · have hi : ∀ i ∈ orbit59, i % 59 ≠ 0 := by decide +kernel
    have := hi _ a
    omega

theorem Block.avoids109 {n : ℕ} (h : Block n) :
    n%109 ≠ 45 ∧ n%109 ≠ 63 ∧ n%109 ≠ 46 ∧ n%109 ≠ 64 := by
  rcases h.1 with h | ⟨_,_,⟨_,_,c⟩|⟨_,_,c⟩|⟨_,_,c⟩⟩
  · unfold SmallNat at h; omega
  · omega
  · omega
  · have hi : ∀ i ∈ orbit109, i%109 ≠ 45 ∧ i%109 ≠ 63 ∧
        i%109 ≠ 46 ∧ i%109 ≠ 64 := by decide +kernel
    have := hi _ c
    omega

private theorem squares_small (n : ℕ) (h : n ≤ 4) (hs : IsSquare n) :
    n = 0 ∨ n = 1 ∨ n = 4 ∨ n = 9 := by
  obtain ⟨m,rfl⟩ := hs
  have hm : m ≤ 2 := by nlinarith
  interval_cases m <;> decide

theorem block_small {n : ℕ} (hn : n ≤ 4) : Block n :=
  ⟨Or.inl (by unfold SmallNat; omega), squares_small _ hn⟩

theorem Block.fact {n : ℕ} (h : Block n) : Block n.factorial := by
  refine ⟨candidate_fact h.1, fun hs => ?_⟩
  have le : n < 2 := lt_of_not_ge (fun hn => factorial_not_square hn hs)
  interval_cases n <;> decide

theorem Block.der {n : ℕ} (h : Block n) : Block (numDerangements n) := by
  refine ⟨candidate_der h.1, fun hs => ?_⟩
  by_cases hn : 8 ≤ n
  · have m : n%8 = 0 ∨ n%8 = 1 := by
      rcases h.1 with h | h
      · unfold SmallNat at h
        omega
      · exact h.2.1
    rcases m with m|m
    · exact (der_zero_mod_eight hn m hs).elim
    · exact (der_one_mod_eight hn m hs).elim
  have small : n ≤ 4 ∨ n = 6 := by
    have := h.1
    unfold Candidate SmallNat at this
    omega
  rcases small with small|rfl
  · interval_cases n <;> first | decide | exact squares_small _ (by decide) hs
  · rw [show numDerangements 6 = 265 by decide] at hs
    obtain ⟨m,hm⟩ := hs
    by_cases hl : m ≤ 16 <;> exfalso <;> nlinarith

theorem Block.root {n : ℕ} (h : Block (n^2)) : Block n := by
  have hm := h.2 ⟨n, sq n⟩
  have hl : n^2 ≤ 9 := by omega
  exact block_small (by nlinarith)

theorem Block.roots {n k : ℕ} (h : Block (n ^ (2^k))) : Block n := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, pow_mul] at h
    exact ih h.root

theorem Block.size {n : ℕ} (h : Block n) :
    n ≤ 4 ∨ n = 6 ∨ n = 9 ∨ n = 24 ∨ 265 ≤ n := by
  have hh := h.1
  unfold Candidate SmallNat at hh
  omega

/-- After leaving the small starting values, the residues 0 and 1
alternate modulo 398. No other reachable residue enters this cycle. -/
theorem Block.step199 {n : ℕ} (h : Block n) (hn : 6 ≤ n) :
    n % 398 = 0 ∨ n % 398 = 1 ∨
    (n % 199 ≠ 0 ∧ numDerangements n % 398 ≠ 0 ∧ numDerangements n % 398 ≠ 1) := by
  rw [der_period 398 n (by decide) (by decide)]
  rcases h.1 with h|⟨_,_,⟨_,a,_⟩|⟨_,a,_⟩|⟨_,a,_⟩⟩
  · have cases : n=6 ∨ n=9 ∨ n=24 := by unfold SmallNat at h; omega
    rcases cases with rfl|rfl|rfl <;> decide
  · exact .inl a
  · exact .inr (.inl a)
  · have hi : ∀ i ∈ orbit199, i % 199 ≠ 0 ∧ i ≠ 0 ∧ i ≠ 1 := by decide +kernel
    have := (hi _ a).1
    exact .inr (.inr ⟨by omega,(hi _ (close199 _ a)).2⟩)

theorem Block.mod8 {n : ℕ} (h : Block n) (hn : 8 ≤ n) : n%8 = 0 ∨ n%8 = 1 := by
  rcases h.1 with h|h
  · unfold SmallNat at h
    omega
  · exact h.2.1

end ThreeFours

namespace ThreeFours

/-- Some number of squarings clears all the final square roots. -/
def OneShape (x : ℝ) : Prop :=
  ∃ k : ℕ, (∃ n : ℕ, Block n ∧ |x|^(2^k : ℕ) = n) ∨
    |x|^(2^k : ℕ) = 2/5 ∨ |x|^(2^k : ℕ) = 4/9

theorem OneShape.of_block {n : ℕ} (h : Block n) : OneShape n :=
  ⟨0, Or.inl ⟨n,h,by simp⟩⟩

theorem OneShape.natural {n : ℕ} (h : OneShape n) : Block n := by
  obtain ⟨k, hk⟩ := h
  rw [Nat.abs_cast] at hk
  let m := n^(2^k : ℕ)
  have he : (n : ℝ)^(2^k : ℕ) = (m : ℝ) := by simp [m]
  rw [he] at hk
  rcases hk with ⟨a,ha,eq⟩ | heq | heq
  · have eq' : m = a := by exact_mod_cast eq
    exact Block.roots (k := k) (show Block m from eq'.symm ▸ ha)
  · have : (5 : ℝ) * m = 2 := by linarith
    have : 5 * m = 2 := by exact_mod_cast this
    omega
  · have : (9 : ℝ) * m = 4 := by linarith
    have : 9 * m = 4 := by exact_mod_cast this
    omega

private theorem OneShape.root {x : ℝ} (h : OneShape x) (hx : 0 ≤ x) :
    OneShape (Real.sqrt x) := by
  obtain ⟨k, hk⟩ := h
  use k+1
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _), pow_succ', pow_mul,
    Real.sq_sqrt hx, abs_of_nonneg hx] using hk

private theorem one_shape {i : ℕ} {x : ℝ} (h : Writes i x) : i = 1 → OneShape x := by
  induction h with
  | lit h =>
    intro he
    rcases h with ⟨_,rfl|rfl|rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · exact ⟨0, Or.inl ⟨4, block_small le_rfl, by norm_num⟩⟩
    · exact ⟨0, Or.inr (Or.inl (by norm_num))⟩
    · exact ⟨0, Or.inr (Or.inr (by norm_num))⟩
    · omega
    · omega
  | neg _ ih => intro he; simpa [OneShape] using ih he
  | sqrt _ hx ih => exact fun he => (ih he).root hx
  | fact _ ih => exact fun he => .of_block (ih he).natural.fact
  | der _ ih => exact fun he => .of_block (ih he).natural.der
  | add hx hy _ _ | sub hx hy _ _ | mul hx hy _ _
  | div hx hy _ _ _ | pow hx hy _ _ _ =>
    have := hx.positive
    have := hy.positive
    omega

theorem Writes.oneShape {x : ℝ} (h : Writes 1 x) : OneShape x := one_shape h rfl

/-- The arithmetic obstruction for all finite single-4 expressions, with
no upper bound on the number, order, or sizes of the unary operations. -/
theorem one_four_divisibility {n : ℕ} (h : Writes 1 n) : 59 ∣ n ↔ 199 ∣ n :=
  h.oneShape.natural.divisibility

end ThreeFours

/-! Gaps between valuations of factorials of one-digit integers. -/
namespace ThreeFours
open Nat

def UnaryPair (m n : ℕ) : Prop := n = m.factorial ∨ n = numDerangements m

theorem UnaryPair.input {m n : ℕ} (h : UnaryPair m n) (hl : 265 ≤ n) : 6 ≤ m := by
  by_contra! hsmall
  rcases h with rfl|rfl <;> interval_cases m <;> revert hl <;> decide

theorem UnaryPair.bounds {m n : ℕ} (h : UnaryPair m n) (hl : 6 ≤ m) :
    m.factorial ≤ 3*n ∧ n ≤ m.factorial ∧ m < n := by
  have lg : 3*m < m.factorial := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [factorial_succ,mul_comm 3]
    have := Nat.factorial_le (show 5 ≤ a by omega)
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (by decide : 3 < 5!) this) (by omega)
  have := der_bounds (show 3 ≤ m by omega)
  rcases h with rfl|rfl <;> omega

private theorem origin_aux {i : ℕ} {x : ℝ} (h : Writes i x) : i = 1 →
    ∀ {n : ℕ}, 265 ≤ n → |x| = n → ∃ m : ℕ, Writes 1 m ∧ UnaryPair m n := by
  induction h with
  | lit h =>
    rintro rfl n hn e
    have hl : |(n:ℝ)| ≤ 4 := by
      rw [← e,abs_abs]
      rcases h with ⟨_,rfl|rfl|rfl⟩|⟨h,_⟩|⟨h,_⟩ <;> norm_num at *
    rw [Nat.abs_cast] at hl
    have : n ≤ 4 := by exact_mod_cast hl
    omega
  | neg _ ih => intro hi n hn e; exact ih hi hn (by rwa [abs_neg] at e)
  | @sqrt i x hx hx0 _ =>
    rintro rfl n hn e
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at e
    have ex : x = ((n^2:ℕ):ℝ) := by rw [Nat.cast_pow,← e,Real.sq_sqrt hx0]
    rw [ex] at hx
    have h := hx.oneShape.natural.2 ⟨n,sq _⟩
    have : n^2 ≤ 9 := by omega
    nlinarith
  | @fact i m h _ =>
    rintro rfl n hn e
    rw [Nat.abs_cast,Nat.cast_inj] at e
    exact ⟨m,h,.inl e.symm⟩
  | @der i m h _ =>
    rintro rfl n hn e
    rw [Nat.abs_cast,Nat.cast_inj] at e
    exact ⟨m,h,.inr e.symm⟩
  | add h g _ _ | sub h g _ _ | mul h g _ _ | div h g _ _ _ | pow h g _ _ _ =>
    have := h.positive
    have := g.positive
    intro hi
    omega

theorem Writes.origin {n : ℕ} (h : Writes 1 n) (hn : 265 ≤ n) :
    ∃ m : ℕ, Writes 1 m ∧ UnaryPair m n :=
  origin_aux h rfl hn (Nat.abs_cast _)

private theorem separate {i j a b : ℕ} (wi : Writes 1 i) (wj : Writes 1 j)
    (u : UnaryPair i a) (v : UnaryPair j b) (hi : 6 ≤ i) (lt : i < j) : 5*a ≤ b := by
  have ba := u.bounds hi
  have bb := v.bounds (by omega)
  suffices 15*i.factorial ≤ j.factorial by omega
  by_cases hj : 15 ≤ j
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [factorial_succ]
    exact Nat.mul_le_mul hj (factorial_le (by omega))
  · have := wi.oneShape.natural.size
    have := wj.oneShape.natural.size
    obtain rfl : i = 6 := by omega
    obtain rfl : j = 9 := by omega
    decide

local instance gapPrime : Fact (Nat.Prime 199) := ⟨by norm_num⟩

def f199 (n : ℕ) := n.factorial.factorization 199

theorem f199_bounds (n : ℕ) : n/199 ≤ f199 n ∧ f199 n ≤ n/198 := by
  have p := Fact.out (p := Nat.Prime 199)
  refine ⟨?_,Nat.factorization_factorial_le_div_pred p n⟩
  rw [f199,Nat.factorization_def _ p,← padicValNat_mul_div_factorial n,
    padicValNat_factorial_mul]
  omega

/-- The gap between one-digit inputs controls both their heights and their factorials. -/
theorem digit_gap {a b : ℕ} (x : Writes 1 a) (y : Writes 1 b) (ha : 265 ≤ a)
    (lt : b < a) : 5*b ≤ 2*a := by
  by_cases hb : 265 ≤ b
  · obtain ⟨i,wi,u⟩ := x.origin ha
    obtain ⟨j,wj,v⟩ := y.origin hb
    have hi := u.input ha
    have hj := v.input hb
    rcases lt_trichotomy j i with l|rfl|l
    · have := separate wj wi v u hj l; omega
    · have := der_bounds (show 3 ≤ j by omega)
      rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> omega
    · have := separate wi wj u v hi l; omega
  have := y.oneShape.natural.size
  omega

local instance seed59 : Fact (Nat.Prime 59) := ⟨by decide⟩

/-- The gap in one-digit inputs orders both coordinates of the factorial seed. -/
theorem seed_gap {a b : ℕ} (wa : Writes 1 a) (wb : Writes 1 b) (ha : 265 ≤ a) (lt : a < b) :
    2*f199 a < f199 b ∧ padicValNat 59 a.factorial < padicValNat 59 b.factorial := by
  have := digit_gap wb wa (by omega) lt
  constructor
  · have := f199_bounds a
    have := f199_bounds b
    -- The crude Legendre bounds alone leave a = 396 and a = 397.
    have := wa.oneShape.natural.mod8 (by omega)
    by_cases h : a < 396
    · omega
    have : 400 ≤ a := by omega
    omega
  have hi := Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 59) a
  rw [Nat.factorization_def _ (by decide : Nat.Prime 59)] at hi
  rw [← padicValNat_mul_div_factorial b,padicValNat_factorial_mul]
  omega

end ThreeFours

/-! Control of powers of two dividing differences of subfactorials. -/
namespace ThreeFours.Cancel
open Nat
local notation "D" => numDerangements

theorem der_even {n : ℕ} (e : n%2 = 0) : D n = n*D (n-1)+1 := by
  cases n with
  | zero => decide
  | succ k =>
    have odd : Odd k := Nat.odd_iff.mpr (by omega)
    have h := numDerangements_succ k
    rw [odd.neg_one_pow,sub_neg_eq_add] at h
    exact_mod_cast h

theorem der_odd {n : ℕ} (e : n%2 = 1) : D n + 1 = n*D (n-1) := by
  cases n with
  | zero => omega
  | succ k =>
    have ev : Even k := Nat.even_iff.mpr (by omega)
    have h := numDerangements_succ k
    rw [ev.neg_one_pow] at h
    exact_mod_cast (eq_sub_iff_add_eq.mp h)

theorem prev4 {n : ℕ} (e : n%8 = 0) (hn : 0 < n) : D (n-1)%4 = 2 := by
  rw [der_period 4 _ (by decide) (by decide),show (n-1)%4 = 3 by omega]
  decide

theorem der_even16 {n : ℕ} (e : n%8 = 0) : D n % 16 = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · decide
  have hd := Nat.mul_dvd_mul (show 8 ∣ n by omega)
    (show 2 ∣ D (n-1) by have := prev4 e hn; omega)
  rw [der_even (by omega : n%2 = 0)]
  omega

theorem derParity (n : ℕ) : D n%2 = 1 - n%2 := by
  rw [der_period 2 n (by decide) (by decide)]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> decide

private theorem prev_congr {n m t : ℕ} (ht : 0 < t) (ev : Even t)
    (em : m%8 = 0) (lt : m < n) (h : t ∣ n-m) :
    m * D (m-1) ≡ m * D (n-1) [MOD 4*t] := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp; rfl
  have he : m-1 ≡ n-1 [MOD t] := by
    rw [Nat.modEq_iff_dvd' (by omega : m-1 ≤ n-1),show n-1-(m-1) = n-m by omega]
    exact h
  have g : D (m-1) ≡ D (n-1) [MOD t] := by
    unfold Nat.ModEq at *
    rw [der_period t _ ht ev,der_period t _ ht ev,he]
  exact (g.mul_left' m).of_dvd (Nat.mul_dvd_mul (by omega : 4 ∣ m) (dvd_refl t))

/-- If m and n are divisible by 8, D(n)-D(m) agrees with
(n-m)D(n-1) modulo four times any even divisor of n-m. -/
private theorem even_congr {n m t : ℕ} (ht : 0 < t) (ev : Even t)
    (en : n%8 = 0) (em : m%8 = 0) (lt : m < n) (h : t ∣ n-m) :
    D m + (n-m) * D (n-1) ≡ D n [MOD 4*t] := by
  rw [der_even (by omega : m%2 = 0),der_even (by omega : n%2 = 0)]
  have g := ((prev_congr ht ev em lt h).add_right 1).add_right ((n-m)*D (n-1))
  rwa [add_right_comm (m * D (n-1)) 1,← add_mul,Nat.add_sub_of_le lt.le] at g

private theorem two_step {n m t : ℕ} (ht : 0 < t) (ev : Even t)
    (en : n%8 = 0) (em : m%8 = 0) (lt : m < n) (h : t ∣ n-m) :
    D m ≡ D n [MOD 2*t] := by
  have dv := Nat.mul_dvd_mul h (show 2 ∣ D (n-1) by
    have := prev4 en (by omega); omega)
  rw [mul_comm t 2] at dv
  have hd := (Nat.modEq_zero_iff_dvd.mpr dv).symm.add_left (D m)
  rw [add_zero] at hd
  exact hd.trans ((even_congr ht ev en em lt h).of_dvd
    (Nat.mul_dvd_mul (by decide : 2 ∣ 4) (dvd_refl t)))

private theorem even_ne {n m t : ℕ} (ht : 0 < t) (ev : Even t)
    (en : n%8 = 0) (em : m%8 = 0) (lt : m < n) (h : t ∣ n-m) (hn : ¬2*t ∣ n-m) :
    ¬ D m ≡ D n [MOD 4*t] := by
  intro eq
  have z := (even_congr ht ev en em lt h).trans eq.symm
  have d : 4*t ∣ (n-m)*D (n-1) := by
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp z.symm
  obtain ⟨c,hc⟩ := h
  rw [hc,mul_assoc,mul_comm 4 t,Nat.mul_dvd_mul_iff_left ht] at d
  rw [hc,mul_comm 2 t,Nat.mul_dvd_mul_iff_left ht] at hn
  have hd := prev4 en (by omega)
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,hd] at d
  omega

private theorem odd_ne {n m t : ℕ} (ht : 0 < t) (ev : Even t)
    (en : n%8 = 1) (em : m%8 = 1) (lt : m < n) (h : t ∣ n-m) (hn : ¬2*t ∣ n-m) :
    ¬ D m ≡ D n [MOD 2*t] := by
  intro eq
  have p := two_step ht ev (by omega : (n-1)%8 = 0) (by omega : (m-1)%8 = 0)
    (by omega) (by rwa [show n-1-(m-1) = n-m by omega])
  have g := eq.add_right 1
  rw [der_odd (by omega : m%2 = 1),der_odd (by omega : n%2 = 1)] at g
  have z := (p.mul_left m).symm.trans g
  have d := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ lt.le)).mp z
  rw [← Nat.sub_mul] at d
  obtain ⟨c,hc⟩ := h
  rw [hc,mul_assoc,mul_comm 2 t,Nat.mul_dvd_mul_iff_left ht] at d
  rw [hc,mul_comm 2 t,Nat.mul_dvd_mul_iff_left ht] at hn
  have hd := derParity (n-1)
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,show D (n-1)%2 = 1 by omega] at d
  omega

/-- A congruence between different subfactorials bounds its modulus by
twice the larger input, for the indices reachable from one digit. -/
theorem der_diff {n m k : ℕ} (wn : Writes 1 n) (wm : m = 0 ∨ Writes 1 m)
    (hn : 8 ≤ n) (hm : m = 0 ∨ 6 ≤ m) (lt : m < n)
    (c : D m ≡ D n [MOD 2^k]) : 2^k ≤ 2*n := by
  by_cases hk : k ≤ 3
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  have sm : D m%16 = D n%16 :=
    c.of_dvd (show 16 ∣ 2^k from Nat.pow_dvd_pow 2 (show 4 ≤ k by omega))
  have par : m%2 = n%2 := by
    have := derParity m
    have := derParity n
    omega
  have em : m%8 = 0 ∨ m%8 = 1 := by
    by_cases h : 8 ≤ m
    · exact (wm.resolve_left (by omega)).oneShape.natural.mod8 h
    rcases hm with rfl|hm
    · decide
    have := (wm.resolve_left (by omega)).oneShape.natural.size
    obtain rfl : m = 6 := by omega
    rw [der_even16 (by have := wn.oneShape.natural.mod8 hn; omega : n%8 = 0)] at sm
    contradiction
  have en := wn.oneShape.natural.mod8 hn
  let j := padicValNat 2 (n-m)
  have dv : 2^j ∣ n-m := pow_padicValNat_dvd
  have nj : n-m ≠ 0 := by omega
  have nd : ¬2*2^j ∣ n-m := by
    rw [← pow_succ',padicValNat_dvd_iff_le nj]
    exact Nat.not_succ_le_self _
  have ep : Even (2^j) := Nat.even_iff.mpr (by
    have hj : 0 < j := (padicValNat_dvd_iff_le (n := 1) nj).mp (by norm_num; omega)
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ hj.ne'))
  have le : k ≤ j+1 := by
    by_contra! h
    rcases en with e|e
    · apply even_ne (by positivity) ep e (by omega : m%8 = 0) lt dv nd
      apply c.of_dvd
      rw [mul_comm, show (4:ℕ) = 2^2 by decide, ← pow_add]
      exact Nat.pow_dvd_pow 2 (by omega)
    · apply odd_ne (by positivity) ep e (by omega : m%8 = 1) lt dv nd
      apply c.of_dvd
      rw [← pow_succ']
      exact Nat.pow_dvd_pow 2 (by omega)
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 ((Nat.le_of_dvd (by omega) dv).trans (by omega))

theorem der_2 {n : ℕ} (hn : 6 ≤ n) :
    2 ^ padicValNat 2 (D n) ≤ n := by
  rcases Nat.mod_two_eq_zero_or_one n with ev|od
  · have nz : ¬2 ∣ D n := by have := derParity n; omega
    rw [padicValNat.eq_zero_of_not_dvd nz,pow_zero]
    omega
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  have nz : ¬2 ∣ D k + D (k+1) := by
    have := derParity k
    have := derParity (k+1)
    omega
  rw [numDerangements_add_two k,padicValNat.mul (by omega)
    (by intro h; rw [h] at nz; simp at nz),padicValNat.eq_zero_of_not_dvd nz,add_zero]
  exact (Nat.le_of_dvd (by omega : 0 < k+1) pow_padicValNat_dvd).trans (by omega)

end ThreeFours.Cancel

/-! ## The arithmetic of two successive subfactorials -/
namespace ThreeFours.Cancel
open Nat
local notation "D" => numDerangements
local instance carryPrime59 : Fact (Nat.Prime 59) := ⟨by decide⟩

private theorem residue {t k q : ℕ} (ht : 0 < t) (hd : 2*q ∣ t) (hk : 2*q ∣ k+1)
    (hq : 0 < q) :
    ((D (t-1) * (D k + D (k+1)) : ℕ) : ZMod q) =
      let u := (derMod (2*q) (2*q-1) : ZMod q)
      u * (u + 1) := by
  have e : Even (2*q) := even_two_mul _
  have g : 0 < 2*q := by omega
  have shift (x : ℕ) (hx : 2*q ∣ x+1) : x%(2*q) = 2*q-1 := by
    have := Nat.mod_eq_zero_of_dvd hx
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2*q)] at this
    have l := Nat.mod_lt x g
    by_cases j : x%(2*q)+1 < 2*q
    · rw [Nat.mod_eq_of_lt j] at this; omega
    omega
  have val (x : ℕ) : (D x : ZMod q) = (derMod (2*q) (x%(2*q)) : ZMod q) := by
    rw [← der_period _ _ g e]
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr (Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)).symm
  push_cast
  rw [val,val k,val (k+1),shift _ (by rwa [Nat.sub_add_cancel ht]),shift _ hk,
    Nat.mod_eq_zero_of_dvd hk,derMod,Nat.mod_eq_of_lt (by omega : 1 < 2*q),Nat.cast_one]

def hop (n : ℕ) := D (D n)

/-- The same integer multiplier controls every modulus dividing half of t. -/
theorem multiplier {t : ℕ} (ht : 265 ≤ t) (ev : 2 ∣ t) :
    ∃ c : ℕ, hop t = t*c ∧ 2 ∣ c ∧ ∀ q : ℕ, 0 < q → 2*q ∣ t →
      (c:ZMod q) = let u := (derMod (2*q) (2*q-1) : ZMod q); u*(u+1) := by
  have big := (UnaryPair.bounds (m:=t) (.inr rfl) (by omega)).2.2
  obtain ⟨k,hk⟩ : ∃ k, D t=k+2 := ⟨D t-2,by omega⟩
  have f : k+1=t*D (t-1) := by
    rw [Cancel.der_even (by omega)] at hk
    omega
  have d : 2 ∣ D (t-1) := by have := derParity (t-1); omega
  refine ⟨D (t-1) * (D k + D (k+1)),by rw [hop,hk,numDerangements_add_two,f,mul_assoc],
    dvd_mul_of_dvd_left d _,fun q hq h => ?_⟩
  exact residue (by omega) h (by rw [f]; exact dvd_mul_of_dvd_left h _) hq

theorem hop_step {n : ℕ} (h : 265 ≤ n) (e : 2 ∣ n) :
    265 ≤ hop n ∧ 2 ∣ hop n ∧ padicValNat 2 n < padicValNat 2 (hop n) := by
  obtain ⟨c,f,g,_⟩ := multiplier h e
  have lg := (UnaryPair.bounds (m:=n) (.inr rfl) (by omega)).2.2
  have l := (UnaryPair.bounds (m:=D n) (.inr rfl) (by omega)).2.2
  have hi : 265 ≤ hop n := by unfold hop; omega
  refine ⟨hi,by rw [f]; exact dvd_mul_of_dvd_right g _,?_⟩
  rw [← Nat.succ_le_iff,← padicValNat_dvd_iff_le (by omega : hop n ≠ 0),pow_succ,f]
  exact Nat.mul_dvd_mul pow_padicValNat_dvd g

theorem hop_iter {n : ℕ} (h : 265 ≤ n) (e : 2 ∣ n) (i : ℕ) :
    265 ≤ (hop^[i]) n ∧ 2 ∣ (hop^[i]) n := by
  induction i with
  | zero => exact ⟨h,e⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have q := hop_step ih.1 ih.2
    exact ⟨q.1,q.2.1⟩

theorem hop_strict {n : ℕ} (h : 265 ≤ n) :
    StrictMono (fun k : ℕ => padicValNat 2 ((hop^[k]) n.factorial)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [Function.iterate_succ_apply']
  have u := hop_iter (h.trans (Nat.self_le_factorial n))
    (Nat.dvd_factorial (by decide : 0 < 2) (by omega)) i
  exact (hop_step u.1 u.2).2.2

set_option maxRecDepth 8192 in
theorem previous_even {n : ℕ} (w : Writes 1 n) (hn : 6 ≤ n) (hd : 59 ∣ D n) :
    ∃ t : ℕ, Writes 1 t ∧ 265 ≤ t ∧ t < n ∧
      padicValNat 59 (D n) = padicValNat 59 t ∧
      (D n).factorization 199 = t.factorization 199 ∧ n = D t := by
  have g : 265 ≤ n := by
    have := w.oneShape.natural.size
    by_contra! h
    have hz : D n % 118 = 0 ∨ D n % 118 = 59 := by omega
    rw [der_period 118 n (by decide) (by decide)] at hz
    obtain rfl|rfl|rfl : n = 6 ∨ n = 9 ∨ n = 24 := by omega
    all_goals revert hz; decide +kernel
  have hg : 199 ∣ D n := (one_four_divisibility w.der).mp hd
  have one : n%398 = 1 := by
    have s := w.oneShape.natural.step199 hn
    have dn := der_bounds (show 3 ≤ n by omega)
    have nf := Nat.factorial_le hn
    rw [show (6:ℕ).factorial = 720 by decide] at nf
    have p := w.der.oneShape.natural.step199 (by omega)
    have z : D n%398 = 0 := by omega
    by_contra h
    rw [der_period 398 n (by decide) (by decide),show n%398 = 0 by omega] at z
    contradiction
  obtain ⟨t,wt,pair⟩ := w.origin g
  have ht := pair.input g
  have lt := (pair.bounds ht).2.2
  rcases pair with rfl|rfl
  · have := Nat.dvd_factorial (by decide : 0 < 2) (show 2 ≤ t by omega)
    omega
  have h0 : t % 398 = 0 := by
    have := wt.oneShape.natural.step199 ht
    have := derParity t
    omega
  have td := (one_four_divisibility wt).mpr (show 199 ∣ t by omega)
  have lg : 265 ≤ t := by omega
  obtain ⟨c,hc,_,test⟩ := multiplier lg (by omega)
  have d : ¬59 ∣ c := by
    rw [← ZMod.natCast_eq_zero_iff,test 59 (by decide) (by omega)]
    decide +kernel
  have e : ¬199 ∣ c := by
    rw [← ZMod.natCast_eq_zero_iff,test 199 (by decide) (by omega)]
    decide +kernel
  have nc : c ≠ 0 := by rintro rfl; simp at d
  refine ⟨t,wt,lg,lt,?_,?_,rfl⟩ <;> rw [show D (D t) = t*c from hc]
  · rw [padicValNat.mul (by omega) nc,padicValNat.eq_zero_of_not_dvd d,add_zero]
  · rw [Nat.factorization_mul (by omega) nc,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd e,
      add_zero]

/-- Every high one-digit integer belongs to one factorial orbit.
The two odd valuations are constant on it, while the valuation at 2 increases. -/
theorem orbit {n : ℕ} (w : Writes 1 n) (hp : n.factorization 199 ≠ 0 ∨ padicValNat 59 n ≠ 0) :
    ∃ b i : ℕ, Writes 1 b ∧ 265 ≤ b ∧ n.factorization 199 = f199 b ∧
      padicValNat 59 n = padicValNat 59 b.factorial ∧ n = (hop^[i]) b.factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have nd : 59 ∣ n := by
      by_contra h
      rw [padicValNat.eq_zero_of_not_dvd h,
        Nat.factorization_eq_zero_of_not_dvd (mt (one_four_divisibility w).mpr h)] at hp
      simp at hp
    have nz : n ≠ 0 := by rintro rfl; simp at hp
    have hn : 265 ≤ n := by have := w.oneShape.natural.size; omega
    obtain ⟨a,wa,v⟩ := w.origin hn
    have ha := v.input hn
    have lt := (v.bounds ha).2.2
    rcases v with rfl|rfl
    · have := (Nat.Prime.dvd_factorial (by decide : Nat.Prime 59)).mp nd
      exact ⟨a,0,wa,by have := wa.oneShape.natural.size; omega,rfl,rfl,rfl⟩
    obtain ⟨t,wt,ht,l,v,f,eq⟩ := previous_even wa ha nd
    rw [v,f] at hp
    obtain ⟨b,i,wb,hb,u,r,g⟩ := ih t (by omega) wt hp
    refine ⟨b,i+1,wb,hb,f.trans u,v.trans r,?_⟩
    rw [eq,Function.iterate_succ_apply',hop,g]

theorem der_59 {n : ℕ} (w : Writes 1 n) (hn : 6 ≤ n) : padicValNat 59 (D n) ≤ n := by
  by_cases hd : 59 ∣ D n
  · obtain ⟨t,_,_,lt,e,_⟩ := previous_even w hn hd
    rw [e]
    exact (padicValNat_le_self _).trans lt.le
  · rw [padicValNat.eq_zero_of_not_dvd hd]; omega

theorem fact2 (m : ℕ) : m/2 ≤ padicValNat 2 m.factorial := by
  rw [← padicValNat_mul_div_factorial m,padicValNat_factorial_mul]
  omega

theorem mixed_ne {n m : ℕ} (w : Writes 1 n) (wm : Writes 1 m)
    (hn : 6 ≤ n) (hm : 265 ≤ m)
    (e : padicValNat 59 (D n) = padicValNat 59 m.factorial) :
    padicValNat 2 m.factorial < padicValNat 2 (D n) := by
  have nd : 59 ∣ D n := by
    apply padicValNat.dvd_of_ne_zero
    rw [e,← padicValNat_mul_div_factorial m,padicValNat_factorial_mul]; omega
  obtain ⟨t,wt,ht,_,v,_,eq⟩ := previous_even w hn nd
  have nz : padicValNat 59 t ≠ 0 := by
    rw [← v,e,← padicValNat_mul_div_factorial m,padicValNat_factorial_mul]; omega
  obtain ⟨b,i,wb,hb,_,g,h⟩ := orbit wt (.inr nz)
  obtain rfl : b = m := by
    rcases lt_trichotomy b m with l|l|l
    · have := seed_gap wb wm hb l; omega
    · exact l
    · have := seed_gap wm wb hm l; omega
  rw [eq,h]
  have v := hop_strict hb (show 0 < i+1 by omega)
  simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,hop] using v


end ThreeFours.Cancel

namespace ThreeFours

/-- All rational one-digit magnitudes lie in this explicit superset. -/
def Seed (x : ℝ) : Prop :=
  (∃ n : ℕ, Block n ∧ x = n) ∨ x = 2/5 ∨ x = 4/9 ∨ x = 2/3

private theorem Seed.sqrt {x : ℝ} (h : Seed (x^2)) (hx : 0 ≤ x)
    (hr : ∃ q : ℚ, (q : ℝ) = x) : Seed x := by
  rcases h with ⟨n,hn,e⟩|e|e|e
  · have hi : ∃ z : ℤ, x = z := by
      by_contra he
      exact irrational_nrt_of_notint_nrt 2 n (by simpa using e) he (by decide) hr
    obtain ⟨z,rfl⟩ := hi
    have hz : 0 ≤ z := by exact_mod_cast hx
    lift z to ℕ using hz
    have he : z^2 = n := by exact_mod_cast e
    subst n
    exact .inl ⟨z,hn.root,by simp⟩
  · obtain ⟨q,hq⟩ := hr
    exfalso
    apply (show Irrational (Real.sqrt 10) by norm_num)
    refine ⟨5*q,?_⟩
    push_cast
    rw [hq,show (10:ℝ) = (5*x)^2 by nlinarith,Real.sqrt_sq (by positivity)]
  · exact .inr (.inr (.inr (by nlinarith)))
  · obtain ⟨q,hq⟩ := hr
    exfalso
    apply (show Irrational (Real.sqrt 6) by norm_num)
    refine ⟨3*q,?_⟩
    push_cast
    rw [hq,show (6:ℝ) = (3*x)^2 by nlinarith,Real.sqrt_sq (by positivity)]

private theorem Seed.roots {x : ℝ} {k : ℕ} (h : Seed (x^(2^k : ℕ))) (hx : 0 ≤ x)
    (hr : ∃ q : ℚ, (q : ℝ) = x) : Seed x := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',pow_mul] at h
    apply Seed.sqrt _ hx hr
    obtain ⟨q,hq⟩ := hr
    exact ih h (sq_nonneg _) ⟨q^2,by rw [Rat.cast_pow,hq]⟩

theorem OneShape.seed {x : ℝ} (h : OneShape x) (hx : 0 ≤ x)
    (hr : ∃ q : ℚ, (q : ℝ) = x) : Seed x := by
  obtain ⟨k,hk⟩ := h
  rw [abs_of_nonneg hx] at hk
  apply Seed.roots (k := k) _ hx hr
  rcases hk with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- If a single 4 gives an irrational number, squaring it can be accounted
for by removing one of its final roots. -/
theorem OneShape.square_of_irrational {x : ℝ} (h : OneShape x) (hi : Irrational x) :
    OneShape (x^2) := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero =>
    simp only [pow_zero,pow_one] at hk
    have hr : ∃ q : ℚ, (q:ℝ) = |x| := by
      rcases hk with ⟨n,_,e⟩|e|e
      · exact ⟨n,by simpa using e.symm⟩
      · exact ⟨2/5,by simpa using e.symm⟩
      · exact ⟨4/9,by simpa using e.symm⟩
    rcases abs_choice x with hh | hh
    · rw [hh] at hr; exact (hi hr).elim
    · rw [hh] at hr; exact (hi.neg hr).elim
  | succ k =>
    rw [pow_succ',pow_mul,sq_abs] at hk
    exact ⟨k,by rw [abs_of_nonneg (sq_nonneg _)]; exact hk⟩

end ThreeFours

/-! A rational one-digit magnitude with its factorial or subfactorial input.
The bounded initial list is assigned index zero. -/
namespace ThreeFours.Cancel
open Nat
local notation "D" => numDerangements
local instance entryPrime : Fact (Nat.Prime 59) := ⟨by decide⟩

inductive Entry : ℕ → ℚ → Prop where
  | small {X : ℚ} (h : 1 ≤ 45*X ∧ 45*X ≤ 1080) (e : ∃ t : ℕ, 45*X = t) :
      Entry 0 X
  | fact {n : ℕ} (w : Writes 1 n) (h : 6 ≤ n) : Entry n n.factorial
  | der {n : ℕ} (w : Writes 1 n) (h : 6 ≤ n) : Entry n (D n)

theorem entry_of_write {q : ℚ} (w : Writes 1 (q:ℝ)) (hq : 0 < q) :
    ∃ n, Entry n q := by
  have hs := w.oneShape.seed (Rat.cast_nonneg.mpr hq.le) ⟨q,rfl⟩
  rcases hs with ⟨m,hm,e⟩|e|e|e
  · have eq : q = m := by exact_mod_cast e
    subst q
    by_cases h : 265 ≤ m
    · obtain ⟨n,wn,u⟩ := (show Writes 1 m by simpa using w).origin h
      have l := u.input h
      rcases u with rfl|rfl
      · exact ⟨n,.fact wn l⟩
      · exact ⟨n,.der wn l⟩
    have hu : m ≤ 24 := by have := hm.size; omega
    have hl : 1 ≤ m := (show 0 < m by exact_mod_cast hq)
    refine ⟨0,.small ?_ ⟨45*m,by push_cast; rfl⟩⟩
    have lo : (1:ℚ) ≤ m := by exact_mod_cast hl
    have up : (m:ℚ) ≤ 24 := by exact_mod_cast hu
    constructor <;> linarith
  · have eq : q = 2/5 := by apply Rat.cast_injective (α := ℝ); push_cast; exact e
    exact ⟨0,.small (by rw [eq]; norm_num) ⟨18,by rw [eq]; norm_num⟩⟩
  · have eq : q = 4/9 := by apply Rat.cast_injective (α := ℝ); push_cast; exact e
    exact ⟨0,.small (by rw [eq]; norm_num) ⟨20,by rw [eq]; norm_num⟩⟩
  · have eq : q = 2/3 := by apply Rat.cast_injective (α := ℝ); push_cast; exact e
    exact ⟨0,.small (by rw [eq]; norm_num) ⟨30,by rw [eq]; norm_num⟩⟩

namespace Entry
variable {a b : ℕ} {X Y : ℚ}

theorem scaled (h : Entry a X) : ∃ t : ℕ, 45*X = t := by
  cases h with
  | small _ e => exact e
  | fact _ _ => exact ⟨45*a.factorial,by push_cast; rfl⟩
  | der _ _ => exact ⟨45*D a,by push_cast; rfl⟩

theorem bounds (h : Entry a X) :
    1 ≤ 45*X ∧ X ≤ 24*a.factorial ∧ (a.factorial:ℚ) ≤ 45*X := by
  have fn : (1:ℚ) ≤ a.factorial := by exact_mod_cast Nat.factorial_pos a
  cases h with
  | small v _ => norm_num at *; constructor <;> first | linarith | constructor <;> linarith
  | fact _ _ => exact ⟨by linarith,by linarith,by linarith⟩
  | der _ hn =>
    have u := UnaryPair.bounds (show UnaryPair a (D a) from .inr rfl) hn
    have l : (a.factorial:ℚ) ≤ 3 * D a := by exact_mod_cast u.1
    have t : (D a:ℚ) ≤ a.factorial := by exact_mod_cast u.2.1
    exact ⟨by linarith,by linarith,by linarith⟩

theorem pos (h : Entry a X) : 0 < X := by linarith [h.bounds.1]

theorem big (h : Entry a X) (ha : 0 < a) :
    6 ≤ a ∧ Writes 1 a ∧ (X = a.factorial ∨ X = D a) ∧
    (a.factorial:ℚ) ≤ 3*X ∧ X ≤ a.factorial := by
  cases h with
  | small => omega
  | fact w hn => exact ⟨hn,w,.inl rfl,by linarith [Nat.cast_nonneg (α := ℚ) (a.factorial)],le_rfl⟩
  | der w hn =>
    have u := UnaryPair.bounds (show UnaryPair a (D a) from .inr rfl) hn
    exact ⟨hn,w,.inr rfl,by exact_mod_cast u.1,by exact_mod_cast u.2.1⟩

theorem spacing (h : Entry a X) (g : Entry b Y) (l : b < a) : 2*Y ≤ X := by
  obtain ⟨ha,_,_,lo,_⟩ := h.big (by omega)
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · have f := Nat.factorial_le ha
    rw [show (6:ℕ).factorial = 720 by decide] at f
    have : (720:ℚ) ≤ a.factorial := by exact_mod_cast f
    have := g.bounds.2.1
    rw [Nat.factorial_zero] at this
    push_cast at this
    linarith
  obtain ⟨hb,_,_,_,up⟩ := g.big hb
  have e : 6*b.factorial ≤ a.factorial := by
    apply le_trans _ (Nat.factorial_le (show b+1 ≤ a from l))
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have : 6*(b.factorial:ℚ) ≤ a.factorial := by exact_mod_cast e
  linarith

theorem index_le (h : Entry a X) (g : Entry b Y) (hxy : Y ≤ X) : b ≤ a := by
  by_contra! l
  linarith [g.spacing h l,g.pos]

theorem same (h : Entry a X) (g : Entry a Y) (ha : 0 < a) (lt : Y < X) :
    X = a.factorial ∧ Y = D a := by
  obtain ⟨_,_,u,_,ux⟩ := h.big ha
  obtain ⟨_,_,v,_,uy⟩ := g.big ha
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> first | exact ⟨rfl,rfl⟩ | linarith

theorem gap (h : Entry a X) (g : Entry b Y) (l : Y < X) : X ≤ 1080*(X-Y) := by
  rcases (h.index_le g l.le).lt_or_eq with e|e
  · linarith [h.spacing g e,g.pos]
  subst b
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · obtain ⟨m,hm⟩ := h.scaled
    obtain ⟨n,hn⟩ := g.scaled
    have : (n:ℚ) < m := by linarith
    have mn : n + 1 ≤ m := by exact_mod_cast this
    have : (n:ℚ) + 1 ≤ m := by exact_mod_cast mn
    have := h.bounds.2.1
    norm_num at this
    linarith
  obtain ⟨rfl,rfl⟩ := h.same g ha l
  have lo := (h.big ha).1
  have up : 5*(D a:ℚ) ≤ 2*a.factorial := by
    exact_mod_cast (der_bounds (show 3 ≤ a by omega)).2
  linarith [g.pos]

/-- At each of the two test primes the valuation is at most linear in
the input. The additive constant also covers the bounded initial list. -/
theorem val (h : Entry a X) {p : ℕ} (hp : p = 2 ∨ p = 59) :
    0 ≤ padicValRat p X ∧ padicValRat p X ≤ (a:ℤ)+1080 := by
  have pp : Nat.Prime p := by rcases hp with rfl|rfl <;> decide
  let : Fact p.Prime := ⟨pp⟩
  have nx := h.pos.ne'
  cases h with
  | small v e =>
    obtain ⟨m,hm⟩ := e
    have u : m ≤ 1080 := by exact_mod_cast (show (m:ℚ) ≤ 1080 by linarith)
    have hd : ¬p ∣ 45 := by rcases hp with rfl|rfl <;> decide
    have z : padicValRat p 45 = 0 := by
      simpa using (show padicValRat p (45:ℕ) = 0 by
        rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hd]; rfl)
    rw [← zero_add (padicValRat p X),← z,← padicValRat.mul (by decide) nx,hm,padicValRat.of_nat]
    have := padicValNat_le_self (p := p) m
    omega
  | fact _ _ =>
    rw [padicValRat.of_nat]
    have := padicValNat_factorial_le p a
    omega
  | der w ha =>
    rw [padicValRat.of_nat]
    rcases hp with rfl|rfl
    · have h2 := der_2 ha
      have := Nat.lt_two_pow_self (n := padicValNat 2 (D a))
      omega
    · have := der_59 w ha
      omega

end Entry
end ThreeFours.Cancel
