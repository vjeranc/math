import Proofs.Expressions.Real.MinimumFor91.Secant

namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {n m k a i j d b : ℕ} {X Y R Z q : ℚ}

theorem shared_close (s : SumData X Y q R (2^(j+1))) (x : Digit X) (z : Digit Z)
    (l : 0 < p Z) (px : p X=0) (e : Linked R Z) : Close R (j+1) := by
  obtain ⟨a,i,u⟩ := ray z l
  have pq := s.qpos x.1
  have eq := e.p_eq pq z.1
  have f : p Z = (↑(2^(j+1):ℕ):ℤ) * p (1+q) := by
    rw [← eq]; unfold p at *; rw [s.total_val x.1,px,zero_add]
  have h : (↑(2^(j+1):ℕ):ℤ) ≤ p Z := by
    rw [f] at l ⊢
    have := pos_of_mul_pos_right l (by positivity)
    exact le_mul_of_one_le_right (by positivity) (by omega)
  rw [u.values.1] at h
  have := (f199_bounds a).2
  exact close u z (d:=1) (by rwa [pow_one]) pq (by decide) (by omega)

theorem chord (s : SumData X Y q R (2^(j+1))) (x : Digit X) (y : Digit Y)
    (ne : X≠Y) : Chord X Y R (j+1) :=
  ⟨x,y,s.order.lt_of_ne ne.symm,s.qpos x.1,-q,
    by rw [s.even.neg_pow,s.ratio],by rw [sub_neg_eq_add,s.total]⟩

theorem upper7 (x : Top n) (y : m=0 ∨ Top m) (l : m<n)
    (c : Chord (D n) (D m) R j) :
    0 ≤ padicValRat 7 R ∧
    padicValRat 7 R ≤ (↑(2^j:ℕ):ℤ)*padicValNat 7 (n-m) := by
  have vx : padicValRat 7 (D n:ℚ) = 0 := by
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd]
    · rfl
    have dv := x.dv (by decide : 14 ∣ (265:ℕ).factorial)
    rw [← Nat.dvd_mod_iff (by decide : 7 ∣ 14),der_period _ _ (by decide) (by decide),
      Nat.mod_eq_zero_of_dvd dv]
    decide
  have ge := (c.formula 7).1
  rw [vx,padicValRat.of_nat] at ge
  refine ⟨by omega,?_⟩
  rcases le_or_gt (padicValRat 7 R) 0 with a|a
  · exact a.trans (by positivity)
  rw [(c.lift 7 vx a).1 (by decide +kernel),(x.vals y l).2.1,← Nat.cast_sub l.le,padicValRat.of_nat]

theorem shared_exp (x : Top n) (y : m=0 ∨ Top m) (l : m<n)
    (c : Chord (D n) (D m) R j) (h : Close R j) (px : p (D n)=0) (py : p (D m)=0)
    (z : Digit Z) (hz : 0 < p Z) (e : Relation ((91:ℚ)^(2^k*(2^j:ℕ))) R Z) :
    100*(2^j:ℕ) ≤ n ∧ 91^(2^k*(2^j:ℕ)) ≤ (2*n)^(7*(2^j:ℕ)) := by
  have hn := x.big
  have dg := der_gt l (by omega)
  let r := padicValNat 2 (D n-D m)
  let u := padicValNat 7 (n-m)
  have bd : 2^r ≤ 2*n := by
    apply der_diff x.write (y.imp_right Top.write) (by omega)
      (y.imp_right fun h => by have := h.big; omega) l
    exact (Nat.modEq_iff_dvd' dg.le).mpr pow_padicValNat_dvd
  have bu : 2^u ≤ 2*n := (Nat.pow_le_pow_left (by decide : 2 ≤ 7) u).trans
    ((Nat.le_of_dvd (by omega : 0 < n-m) pow_padicValNat_dvd).trans (by omega))
  obtain ⟨vx,_,count⟩ := c.odd h px py
  have hd : 0 < (↑(2^j:ℕ):ℤ) := by positivity
  have hi := (c.lift 2 vx (by have := h.two; omega)).2 (by decide +kernel)
  rw [← Nat.cast_sub dg.le,padicValRat.of_nat] at count hi
  have rj : 8+j ≤ r := by unfold r; omega
  have bit := Nat.pow_le_pow_right (by decide : 0 < 2) rj
  rw [pow_add] at bit
  refine ⟨by omega,?_⟩
  obtain ⟨a,i,v⟩ := ray z hz
  have vals := v.values
  have lo : padicValRat 7 Z ≤ padicValRat 2 Z := by
    rw [vals.2.2.1,vals.2.2.2.2.1]
    have := v_bounds 2 a (by decide)
    have := v_bounds 7 a (by decide)
    omega
  have nz : 0 ≤ padicValRat 7 Z := by
    rw [vals.2.2.1]; have := v_bounds 7 a (by decide); omega
  have e' := e
  rw [← pow_add] at e'
  have e0 : Linked R Z := linked z.1 hz c.pos (le_trans (le_min px.ge py.ge) (c.formula 199).1)
    (k:=k+j) e'
  have eq := e0.two c.pos z.1
  have w : padicValRat 7 Z ≤ (↑(2^j:ℕ):ℤ)*r := by
    change padicValRat 2 R + _ ≤ (↑(2^j:ℕ):ℤ)*r at hi
    have := mul_nonneg hd.le (Int.natCast_nonneg j)
    omega
  obtain ⟨w1,w2⟩ := upper7 x y l c
  have size : 2^k*(2^j:ℕ) ≤ (2^j:ℕ)*max r u := by
    have a1 := w.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (le_max_left r u)) hd.le)
    have a2 := w2.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (le_max_right r u)) hd.le)
    have v7 : padicValRat 7 ((91:ℚ)^(2^k*(2^j:ℕ))) = (↑(2^k*(2^j:ℕ)):ℤ) := by
      rw [padicValRat.pow,show padicValRat 7 (91:ℚ)=1 by decide +kernel,mul_one]
    have t : 0 < (91:ℚ)^(2^k*(2^j:ℕ)) := by positivity
    have rem := (show p R = p Z from e0.p_eq c.pos z.1)
    suffices (↑(2^k*(2^j:ℕ)):ℤ) ≤ (↑(2^j:ℕ):ℤ)*↑(max r u) by exact_mod_cast this
    rcases e with e|e|e
    · have f := congrArg p e
      unfold p at f hz rem
      rw [padicValRat.pow,show padicValRat 199 (91:ℚ)=0 by decide +kernel,mul_zero,
        padicValRat.mul c.pos.ne' z.1.ne'] at f
      omega
    · have f := congrArg (padicValRat 7) e
      rw [padicValRat.mul t.ne' z.1.ne',v7] at f
      omega
    · have f := congrArg (padicValRat 7) e
      rw [padicValRat.mul t.ne' c.pos.ne',v7] at f
      omega
  have a0 : 2^(max r u) ≤ 2*n := by
    rcases le_total r u with t|t
    · rwa [max_eq_right t]
    · rwa [max_eq_left t]
  apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 91) size)
  apply le_trans (Nat.pow_le_pow_left (by decide : 91 ≤ 2^7) _)
  rw [← pow_mul,← mul_assoc,mul_comm (7*2^j) (max r u),pow_mul]
  exact Nat.pow_le_pow_left a0 _

end ThreeFours.NinetyOne.Geo
