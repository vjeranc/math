import Math.ThreeFours.Unary
/-! An obstruction to constant input access, in the unrestricted real grammar.
The index of the highest set bit may be supplied for free. -/
namespace ThreeFours.Tape
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Finset
variable {n x i m : ℕ}

theorem isolated (w : Writes 1 (n:ℝ)) (big : 265 ≤ n)
    (lo : 2^n.log2 ≤ x) (hi : x < 2^(n.log2+1)) (dif : x ≠ n) : ¬Writes 1 (x:ℝ) := by
  intro v
  have a := Nat.log2_self_le (show n ≠ 0 by omega)
  have b : n < 2^(n.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at b hi
  rcases Nat.lt_or_gt_of_ne dif with h | h
  · have := digit_gap w v big h
    omega
  have := digit_gap v w (by omega) h
  omega

theorem flip (w : Writes 1 (n:ℝ)) (big : 265 ≤ n) (p : i < n.log2) :
    2^n.log2 ≤ (n ^^^ 2^i) ∧ (n ^^^ 2^i) < 2^(n.log2+1) ∧
    ¬Writes 1 ((n ^^^ 2^i : ℕ):ℝ) := by
  have f : (n ^^^ 2^i).testBit n.log2 = true := by
    rw [Nat.testBit_xor,Nat.testBit_two_pow,Nat.testBit_log2 (by omega)]
    simp [p.ne]
  have lo : 2^n.log2 ≤ (n ^^^ 2^i) := by
    by_contra! h
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow h).symm.trans f)
  have hi : (n ^^^ 2^i) < 2^(n.log2+1) := by
    apply Nat.xor_lt_two_pow
    · rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide) _
    exact pow_lt_pow_right₀ (by decide) (by omega)
  refine ⟨lo,hi,isolated w big lo hi ?_⟩
  intro eq
  have h := congrArg (fun u : ℕ => u.testBit i) eq
  simp at h

/-- A set of observed input positions that certifies a yes answer, with
    the length known. The set may depend on the input. -/
def Observed (n : ℕ) (s : Finset ℕ) :=
  ∀ x : ℕ, 2^n.log2 ≤ x → x < 2^(n.log2+1) →
    (∀ i ∈ s, x.testBit i = n.testBit i) → Writes 1 (x:ℝ)

theorem read_all (w : Writes 1 (n:ℝ)) (big : 265 ≤ n)
    (s : Finset ℕ) (ok : Observed n s) : n.log2 ≤ s.card := by
  rw [← Finset.card_range n.log2]
  apply Finset.card_le_card
  intro i hi
  by_contra h
  obtain ⟨l,u,bad⟩ := flip w big (Finset.mem_range.mp hi)
  apply bad (ok _ l u ?_)
  intro j hj
  have q : i ≠ j := by rintro rfl; contradiction
  simp [Nat.testBit_xor,q]

theorem many (t : ℕ) : ∃ n : ℕ, t ≤ n ∧ Writes 1 (n:ℝ) := by
  induction t with
  | zero => exact ⟨4,by decide,by simpa using four⟩
  | succ t ih =>
    obtain ⟨a,l,w⟩ := ih
    by_cases e : t < 4
    · exact ⟨4,by omega,by simpa using four⟩
    refine ⟨a.factorial,?_,w.fact⟩
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    rw [Nat.factorial_succ]
    have f := Nat.self_le_factorial b
    nlinarith

theorem no_constant (t : ℕ) : ∃ n : ℕ, Writes 1 (n:ℝ) ∧
    ∀ s, Observed n s → t < s.card := by
  obtain ⟨a,l,w⟩ := many (265+2^(t+1))
  refine ⟨a,w,fun s h => ?_⟩
  have u := read_all w (show 265 ≤ a from le_trans (Nat.le_add_right _ _) l) s h
  have big : t+1 ≤ a.log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) (le_trans (Nat.le_add_left _ _) l)
  omega

/-- Any fixed collection of residue tests fails even when the two candidates
    have opposite answers to the one-four question. -/
theorem residue_collision (m t : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, t ≤ n ∧ Writes 1 (n:ℝ) ∧ ¬Writes 1 ((2*n:ℕ):ℝ) ∧
      n % m = (2*n) % m := by
  obtain ⟨a,l,w⟩ := many (265+t+m)
  have f := Nat.self_le_factorial a
  have dv := Nat.dvd_factorial (n:=a) hm (by omega)
  refine ⟨a.factorial,by omega,w.fact,?_,?_⟩
  · intro h
    have := digit_gap h w.fact (by omega) (by omega)
    omega
  rw [Nat.mod_eq_zero_of_dvd dv,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dv _)]

#print axioms read_all
#print axioms no_constant
#print axioms residue_collision
end ThreeFours.Tape
