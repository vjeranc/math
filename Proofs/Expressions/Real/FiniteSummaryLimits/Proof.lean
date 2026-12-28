import Proofs.Expressions.Real.FiniteSummaryLimits.Statement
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

theorem required_bits (w : Writes 1 (n:ℝ)) (big : 265 ≤ n)
    (s : Finset ℕ) (ok : Observed n s) : Finset.range n.log2 ⊆ s := by
  intro i hi
  by_contra h
  obtain ⟨l,u,bad⟩ := flip w big (Finset.mem_range.mp hi)
  apply bad (ok _ l u ?_)
  intro j hj
  have q : i ≠ j := by rintro rfl; contradiction
  simp [Nat.testBit_xor,q]

theorem read_all (w : Writes 1 (n:ℝ)) (big : 265 ≤ n)
    (s : Finset ℕ) (ok : Observed n s) : n.log2 ≤ s.card := by
  simpa using Finset.card_le_card (required_bits w big s ok)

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

theorem no_constant_bit_query_bound (t : ℕ) : ∃ n : ℕ, Writes 1 (n:ℝ) ∧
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
#print axioms no_constant_bit_query_bound
#print axioms residue_collision
end ThreeFours.Tape

namespace ThreeFours.Tape
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- No fixed list of modular features, even with exact bit length and
    a fixed number of high bits, determines the minimum. -/
theorem equal_prefix_and_residue_different_minima (m k t : ℕ) (hm : 0 < m) :
    ∃ x y : ℕ, t ≤ x ∧ t ≤ y ∧ k ≤ x.log2 ∧ y.log2 = x.log2 ∧
      highBits k x = highBits k y ∧ x % m = y % m ∧ Batch.Minimum x 1 ∧ Batch.Minimum y 2 := by
  obtain ⟨a,ma,v⟩ := many m
  let u := a.factorial
  have du : m ∣ u := Nat.dvd_factorial hm ma
  have up : 0 < u := Nat.factorial_pos _
  have w : Writes 1 (u:ℝ) := v.fact
  obtain ⟨x,hx,p⟩ := many (265+t+u+2^(k+2*u))
  have b : 265+t+u ≤ x := le_trans (Nat.le_add_right _ _) hx
  have lt : k+2*u ≤ x.log2 := (Nat.le_log2 (by omega)).mpr ((Nat.le_add_left _ _).trans hx)
  let d := 2^(x.log2-k)
  have size : 2*u < d := Nat.lt_two_pow_self.trans_le (pow_le_pow_right₀ (by decide) (by omega))
  have pos : 0 < d := by omega
  have r := Nat.mod_add_div x d
  rw [mul_comm d] at r
  have rm := Nat.mod_lt x pos
  have aux : ∃ y : ℕ, t ≤ y ∧ y ≠ x ∧ y / d = x / d ∧ x % m = y % m ∧ Writes 2 (y:ℝ) := by
    by_cases h : u ≤ x%d
    · refine ⟨x-u,by omega,by omega,Nat.div_eq_of_lt_le (by omega) ?_,?_,?_⟩
      · rw [Nat.succ_mul]; omega
      · conv_lhs => rw [← Nat.sub_add_cancel (show u ≤ x by omega)]
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd du,Nat.add_zero,Nat.mod_mod]
      rw [Nat.cast_sub (by omega : u ≤ x)]
      exact p.sub w
    refine ⟨x+u,by omega,by omega,Nat.div_eq_of_lt_le (by omega) ?_,?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd du,Nat.add_zero,Nat.mod_mod]
    rw [Nat.cast_add]; exact p.add w
  obtain ⟨y,h,dif,e,eq,g⟩ := aux
  have l := same_length (k:=k) (x:=x) (y:=y) (by omega) (by omega) e
  refine ⟨x,y,by omega,h,by omega,l,by unfold highBits; rw [l]; exact e.symm,eq,
    ⟨p,fun _ f => Writes.positive f⟩,g,?_⟩
  intro j f
  change Writes j (y:ℝ) at f
  by_contra! hj
  have : j = 1 := by have := f.positive; omega
  subst j
  have nz : 0 < y := by
    have := (Nat.le_div_iff_mul_le pos).mp (show 1 ≤ y/d by
      rw [e,Nat.le_div_iff_mul_le pos,one_mul]
      exact le_trans (pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)) (Nat.log2_self_le (by omega)))
    omega
  apply isolated p (by omega) _ _ dif f
  · rw [← l]; exact Nat.log2_self_le (by omega)
  rw [← l]; exact (Nat.log2_lt (by omega)).mp (by omega)

#print axioms equal_prefix_and_residue_different_minima
alias no_constant := no_constant_bit_query_bound
alias prefix_collision := equal_prefix_and_residue_different_minima

end ThreeFours.Tape

namespace ThreeFours.Contexts
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {S : Type*} {n i j : ℕ} {a b : Expr} {q : Expr → S}

theorem separate (hn : 2 ≤ n) (h : Reads q n) (eq : q a = q b)
    (va : val a = i) (vb : val b = j) : i = j := by
  have le : i ≤ n^(2^i) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega : 0 < (2:ℕ))
      Nat.lt_two_pow_self.le |>.trans (Nat.pow_le_pow_left hn _))
  let c := n^(2^i)-i
  have ca : val (roots i (shift a c)) = n := by
    rw [test,shift_val,va,← Nat.cast_add]
    exact_mod_cast (Nat.add_sub_of_le le)
  have cb := h.accepts _ _ (preserve h eq c i) ca
  rw [test,shift_val,vb,← Nat.cast_add] at cb
  have u : j+c=n^(2^i) := by exact_mod_cast cb
  unfold c at u
  omega

theorem no_finite_recognizer [Finite S] (hn : 2 ≤ n) (q : Expr → S) : ¬Reads q n := by
  intro h
  obtain ⟨i,j,dif,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => q (shift .one k))
  have p (k : ℕ) : val (shift .one k) = ((1+k:ℕ):ℝ) := by simp [shift_val,val]
  exact dif (Nat.add_left_cancel (separate hn h e (p i) (p j)))

#print axioms separate
#print axioms no_finite_recognizer
end ThreeFours.Contexts

namespace Proofs.Expressions.Real.FiniteSummaryLimits
open ThreeFours ThreeFours.Tape

theorem proof : Statement := by
  refine ⟨?_, no_constant_bit_query_bound, equal_prefix_and_residue_different_minima, ?_⟩
  · intro n w hn s h
    exact required_bits w hn s h
  · intro S inst n hn q
    exact Contexts.no_finite_recognizer hn q

#print axioms proof
end Proofs.Expressions.Real.FiniteSummaryLimits
