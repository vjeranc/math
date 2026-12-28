import Proofs.Expressions.Real.MinimumFor91.Balance
import Proofs.Expressions.Real.MinimumFor91.SharedRadicalResidues

namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel Checks
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
variable {X Y Z q Q : ℚ} {k d a i j : ℕ}

theorem shared_link (x : Digit X) (y : Digit Y) (z : Digit Z) (hz : 0 < p Z)
    (s : SumData X Y q Q d) (e : Relation ((91:ℚ)^(2^k*d)) Q Z) : Linked Q Z := by
  obtain ⟨j,rfl⟩ := s.dyadic
  rw [← pow_add] at e
  exact linked z.1 hz (s.qpos x.1) (le_trans (le_min (level x.2).nonneg.1
    (level y.2).nonneg.1) (s.lower x.1 y.1 199)) (k:=k+(j+1)) e

theorem shared_equal (x : Digit X) (y : Digit Y) (z : Digit Z) (hz : 0 < p Z)
    (s : SumData X Y q Q d) (e : Linked Q Z) : X ≠ Y := by
  intro eq
  subst Y
  have pq := s.qpos x.1
  have a := s.same x.1 rfl
  have b (p : ℕ) [Fact p.Prime] : padicValRat p Q = padicValRat p X + d*padicValRat p 2 := by
    rw [s.total_val x.1,a,one_add_one_eq_two]
  have px : p X = p Z := by
    have g := b 199
    rw [show padicValRat 199 (2:ℚ) = 0 by decide +kernel,mul_zero,add_zero] at g
    exact g.symm.trans (e.p_eq pq z.1)
  obtain ⟨a,i,u⟩ := ray x (px.symm ▸ hz)
  obtain ⟨b',j,v⟩ := ray z hz
  obtain rfl := eq_of_P u v px
  have g : G Q = G X := (e.g_eq pq z.1).trans (v.values.2.1.trans u.values.2.1.symm)
  unfold G at g
  rw [b 2,b 11,show padicValRat 2 (2:ℚ) = 1 by decide +kernel,
    show padicValRat 11 (2:ℚ) = 0 by decide +kernel] at g
  have := s.pos
  omega

theorem shared_levels (x : Digit X) (y : Digit Y) (z : Digit Z) (hz : 0 < p Z)
    (s : SumData X Y q Q d) (e : Linked Q Z) : p X = p Y := by
  by_contra f
  have pq := s.qpos x.1
  have m : p Z = min (p X) (p Y) := (e.p_eq pq z.1).symm.trans (s.exact_val x.1 y.1 199 f)
  apply e.seven pq z.1
  rcases lt_or_gt_of_ne f with g|g
  · rw [min_eq_left g.le] at m
    obtain ⟨a,i,u⟩ := ray x (hz.trans_eq m)
    obtain ⟨b,j,v⟩ := ray z hz
    obtain rfl := eq_of_P v u m
    have l := lower7 x y (hz.trans_eq m) g
    rw [s.exact_val x.1 y.1 7 l.ne,min_eq_left l.le,u.values.2.2.1,v.values.2.2.1]
  · rw [min_eq_right g.le] at m
    obtain ⟨a,i,u⟩ := ray y (hz.trans_eq m)
    obtain ⟨b,j,v⟩ := ray z hz
    obtain rfl := eq_of_P v u m
    have l := lower7 y x (hz.trans_eq m) g
    rw [s.exact_val x.1 y.1 7 l.ne',min_eq_right l.le,u.values.2.2.1,v.values.2.2.1]

theorem shared_low (x : Digit X) (y : Digit Y) (z : Digit Z) (hz : 0 < p Z)
    (s : SumData X Y q Q d) (e : Linked Q Z) : p X = 0 ∧ p Y = 0 := by
  have px := shared_levels x y z hz s e
  suffices p X ≤ 0 by
    have := (level x.2).nonneg.1
    omega
  by_contra! h
  obtain ⟨a,i,u⟩ := ray x h
  obtain ⟨b,j,v⟩ := ray y (h.trans_eq px)
  obtain rfl := eq_of_P u v px
  have ij : j < i := by
    by_contra! l
    have eq := s.order
    have g : path a j ≤ path a i := by rw [u.eq,v.eq] at eq; exact_mod_cast eq
    have f := (path_inc u.base.2).le_iff_le.mp g
    exact shared_equal x y z hz s e (by rw [u.eq,v.eq,show i=j by omega])
  have va := u.values.2.2.2.2
  have vb := v.values.2.2.2.2
  have h2 : padicValRat 2 Y < padicValRat 2 X := by rw [va.1,vb.1]; omega
  have h11 : padicValRat 11 Y < padicValRat 11 X := by rw [va.2,vb.2]; omega
  have pq := s.qpos x.1
  have yz : Y = Z := by
    obtain ⟨_,_,r⟩ := ray z hz
    have a1 := (e.two pq z.1).symm
    have a2 := (e.eleven pq z.1).symm
    rw [s.exact_val x.1 y.1 2 h2.ne',min_eq_right h2.le] at a1
    rw [s.exact_val x.1 y.1 11 h11.ne',min_eq_right h11.le] at a2
    exact Gtie v r (by rw [G,G,a1,a2]) a1.symm
  subst Z
  apply e.no_unit y.1
  have nz : q ≠ 0 := by
    intro f
    have z := s.ratio
    rw [f,zero_pow s.pos.ne',mul_zero] at z
    exact y.1.ne z
  have neg : padicValRat 11 q < 0 := by
    by_contra! l
    rw [s.ratio_val x.1 y.1 11] at h11
    exact (not_lt_of_ge (le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) l))) h11
  have t := rep_zero (show 0 < padicValRat 11 q⁻¹ by rw [padicValRat.inv]; omega)
  have f : Q/Y = (1+q⁻¹)^d := by
    apply (div_eq_iff y.1.ne').mpr
    rw [← s.total,← s.ratio,mul_comm _ (X * _),mul_assoc,← mul_pow,mul_add,mul_one,
      mul_inv_cancel₀ nz,add_comm]
  rw [f]
  have one : Rep 1 (1:ZMod 11) := by simpa using Rep.nat (M:=11) 1
  simpa using (one.add t).pow d

end ThreeFours.NinetyOne.Geo
