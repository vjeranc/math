import Proofs.Expressions.Real.MinimumFor91.SumBounds

namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel QDomain.Growth Checks
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {n m k a i j d b r : ℕ} {X Y R Z q : ℚ}

theorem split_gap (x : Digit X) (y : Digit Y) (hx : 0 < p X) (hy : 0 < p Y)
    (ne : p X ≠ p Y) (s : Split R X Y) (hr : 0 < R) :
    p R = min (p X) (p Y) ∧ padicValRat 7 R = min (padicValRat 7 X) (padicValRat 7 Y) := by
  refine ⟨s.val x y hr ne,s.val x y hr ?_⟩
  rcases ne.lt_or_gt with l|l
  · exact (lower7 x y hx l).ne
  exact (lower7 y x hy l).ne'

theorem split_seed (x : Ray X b i) (y : Ray Y d j) (v : Ray Z a n) (z : Digit Z)
    (ne : p X ≠ p Y) (hr : 0 < R) (h : Linked R (Z^(2^k:ℕ)))
    (f : p R = min (p X) (p Y)) (g : padicValRat 7 R = min (padicValRat 7 X) (padicValRat 7 Y)) :
    Wrote (min b d) ∧ 2 ≤ 2^k ∧ a < min b d ∧ Ratio a (min b d) (↑(2^k:ℕ)) := by
  rw [x.values.1,y.values.1] at ne
  rcases lt_trichotomy b d with l|rfl|l
  · have u := seed_gap x.base.1 y.base.1 x.base.2 l
    have le : p X < p Y := by rw [x.values.1,y.values.1]; omega
    have lt : padicValRat 7 X < padicValRat 7 Y := by
      rw [x.values.2.2.1,y.values.2.2.1]; exact v_mono x.base y.base l
    rw [min_eq_left le.le] at f
    rw [min_eq_left lt.le] at g
    rw [min_eq_left l.le]; exact ⟨x.base,seed_p x v z hr h f g⟩
  · exact (ne rfl).elim
  · have u := seed_gap y.base.1 x.base.1 y.base.2 l
    have le : p Y < p X := by rw [x.values.1,y.values.1]; omega
    have lt : padicValRat 7 Y < padicValRat 7 X := by
      rw [x.values.2.2.1,y.values.2.2.1]; exact v_mono y.base x.base l
    rw [min_eq_right le.le] at f
    rw [min_eq_right lt.le] at g
    rw [min_eq_right l.le]; exact ⟨y.base,seed_p y v z hr h f g⟩

theorem Split.same (s : Split R X Y) (x : Ray X b j) (y : Ray Y b i)
    (wx : Digit X) (wy : Digit Y) (lt : Y<X) (hr : 0 < R) :
    G R = G Y ∧ padicValRat 2 R = padicValRat 2 Y ∧ (Linked R Y → False) := by
  have ij : i < j := by
    rw [x.eq,y.eq] at lt
    exact (path_inc x.base.2).lt_iff_lt.mp (by exact_mod_cast lt)
  have f : padicValRat 2 Y < padicValRat 2 X := by
    rw [x.values.2.2.2.2.1,y.values.2.2.2.2.1]; omega
  have g : padicValRat 11 Y < padicValRat 11 X := by
    rw [x.values.2.2.2.2.2,y.values.2.2.2.2.2]; omega
  have r := (s.val wx wy hr f.ne').trans (min_eq_right f.le)
  have u := (s.val wx wy hr g.ne').trans (min_eq_right g.le)
  refine ⟨by rw [G,G,r,u],r,?_⟩
  have q : 0 < padicValRat 11 (X/Y) := by rw [padicValRat.div wx.1.ne' wy.1.ne']; omega
  have z := rep_zero q
  have one : Rep 1 (1:ZMod 11) := by simpa using Rep.nat (M:=11) 1
  intro l
  rcases s with s|s
  · apply l.no_unit wy.1
    rw [s,add_div,div_self wy.1.ne']; simpa using z.add one
  have v : Rep (R/Y) (-1:ZMod 11) := by
    rw [s,sub_div,div_self wy.1.ne',sub_eq_add_neg]; simpa using z.add one.neg
  obtain ⟨k,e|e⟩ := l
  · rw [e,mul_div_cancel_right₀ _ wy.1.ne'] at v
    exact mod11 (.inr v)
  obtain ⟨t,b,p⟩ := target_mod k
  have c := v.mul b
  rw [div_mul_eq_mul_div,mul_comm R,← e,div_self wy.1.ne',neg_one_mul] at c
  have j := c.unique one
  rcases p with rfl|rfl|rfl|rfl <;> revert j <;> decide

theorem plus7 (s : ℕ) : ¬7 ∣ 2^s+1 := by
  have u : 2^s ≡ 2^(s%3) [MOD 7] := by
    conv_lhs => rw [← Nat.mod_add_div s 3,pow_add,pow_mul]
    exact (Nat.ModEq.mul_left _ ((by decide : 2^3 ≡ 1 [MOD 7]).pow (s/3))).trans
      (by rw [one_pow,mul_one])
  rw [((u.add_right 1).dvd_iff (dvd_refl _))]
  have t : ∀ i : Fin 3, ¬7 ∣ 2^i.val+1 := by decide
  exact t ⟨_,Nat.mod_lt _ (by decide : 0 < 3)⟩

theorem same_bound (s : Split R X Y) (x : Ray X b (i+r)) (y : Ray Y b i) (pr : 0 < r) :
    0 ≤ padicValRat 7 R ∧ padicValRat 7 R ≤ v 7 b + r := by
  have z := x.base.2
  have n := path_inc z (show i < i+r by omega)
  rw [x.eq,y.eq] at s
  have t := (path_val z i).2.2.1
  rcases s with s|s
  · obtain ⟨c,e,_,u,_⟩ := path_factor z i r
    have no : ¬ 7 ∣ c+1 := fun d => plus7 r (((u.add_right 1).dvd_iff (dvd_refl _)).mp d)
    have lg := (path_big z i).1
    rw [s,e,← Nat.cast_add,← mul_add_one,padicValRat.of_nat,padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd no]
    rw [padicValRat.of_nat] at t
    omega
  rw [s,← Nat.cast_sub n.le,padicValRat.of_nat]
  rw [padicValRat.of_nat] at t
  have := lift7 z i pr
  omega

theorem same_end (s : Split R X Y) (x : Ray X b j) (y : Ray Y b i) (v : Ray Z a n)
    (wx : Digit X) (wy : Digit Y) (z : Digit Z) (lt : Y<X) (hr : 0 < R)
    (h : Linked R (Z^(2^k:ℕ))) : False := by
  obtain ⟨f,u,ne⟩ := s.same x y wx wy lt hr
  have g := h.g_eq hr (pow_pos z.1 _)
  rw [f,y.values.2.1,G_pow,v.values.2.1] at g
  have ex (e : (2:ℕ)^k = 1) : False := by
    rw [e,pow_one] at h
    have id := Gtie y v (f.symm.trans (h.g_eq hr z.1)) (u.symm.trans (h.two hr z.1))
    rw [← id] at h
    exact ne h
  have bnd := seed_g x.base v.base (.inl g.symm) ex
  have ij : i < j := by
    rw [x.eq,y.eq] at lt
    exact (path_inc x.base.2).lt_iff_lt.mp (by exact_mod_cast lt)
  obtain ⟨r,rfl⟩ : ∃ r, j=i+(r+1) := ⟨j-i-1,by omega⟩
  have val := same_bound s x y (by omega)
  let t := path b (i+r)
  have hb := x.base.2
  have l : 265 ≤ t := (path_big hb _).1
  have lo : b ≤ t := (Nat.self_le_factorial b).trans (path_le hb _)
  have up : r+1 ≤ t := by
    have eq : path b 0 + (i+r) ≤ path b (i+r) := by
      generalize i+r = k
      induction k with
      | zero => simp
      | succ k ih => have := path_inc hb (show k < k+1 by omega); omega
    have := (path_big hb 0).1
    unfold t; omega
  have sz : 2*t ≤ D t := by
    have m : t.factorial=t*(t-1).factorial := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ t)] using factorial_succ (t-1)
    have g := Nat.factorial_le (show 3 ≤ t-1 by omega)
    rw [show factorial 3=6 by decide] at g
    have := Nat.mul_le_mul_left t g
    have := der_bounds (show 3 ≤ t by omega)
    omega
  have inp : Writes 1 (D t) := (path_write x.base (i+r)).der
  have a1 : Entry (D t) X := by
    rw [x.eq,show path b (i+(r+1))=hop t from Function.iterate_succ_apply' ..]
    exact .der inp (by omega)
  obtain ⟨_,a2⟩ := entry_of_write wy.2.real wy.1
  have full : Full R b := by simpa using s.full hr x y
  have lo7 := v_bounds 7 b (by decide)
  have bd := sum_window inp (by omega) (show b ≤ D t by omega) hr
    (sum_size a1 a2 (by omega) lt s) ⟨val.1,by omega⟩
  exact sum_end v z hr h x.base full bnd bd

end ThreeFours.NinetyOne.Geo
