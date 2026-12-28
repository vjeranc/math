import Proofs.Expressions.Real.MinimumFor91.Together

namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel Checks
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 73) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩

/-- At height zero this is subtraction. At positive height it also
includes the two choices of relative sign for a common radical. -/
structure Chord (X Y R : ℚ) (j : ℕ) : Prop where
  x : Digit X
  y : Digit Y
  lt : Y < X
  pos : 0 < R
  form : ∃ t : ℚ, Y = X*t^(2^j:ℕ) ∧ R = X*(1-t)^(2^j:ℕ)

variable {X Y R Z t : ℚ} {a i j d k : ℕ}

theorem diffval (p : ℕ) [Fact p.Prime] (hx : X ≠ 0) (hy : Y ≠ 0) (e : X ≠ Y)
    (f : padicValRat p X ≠ padicValRat p Y) :
    padicValRat p (X-Y) = min (padicValRat p X) (padicValRat p Y) := by
  rw [sub_eq_add_neg,padicValRat.add_eq_min (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr e)
    hx (neg_ne_zero.mpr hy) (by rwa [padicValRat.neg]),padicValRat.neg]

theorem diffmin (p : ℕ) [Fact p.Prime] (e : X ≠ Y) :
    min (padicValRat p X) (padicValRat p Y) ≤ padicValRat p (X-Y) := by
  have u := padicValRat.min_le_padicValRat_add (p:=p) (show X + -Y ≠ 0 by
    rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr e)
  rw [padicValRat.neg,← sub_eq_add_neg] at u; exact u

theorem dyadic_lift (p : ℕ) [Fact p.Prime] (base : 0 < padicValRat p (1-t))
    (nz : 1 - t^(2^j:ℕ) ≠ 0) :
    (padicValRat p 2 = 0 → padicValRat p (1-t^(2^j:ℕ)) = padicValRat p (1-t)) ∧
    (padicValRat p 2 = 1 → padicValRat p (1-t) + j ≤ padicValRat p (1-t^(2^j:ℕ))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 1-t^(2^(j+1):ℕ) = (1-t^(2^j:ℕ))*(2-(1-t^(2^j:ℕ))) := by
      rw [pow_succ (2:ℕ),pow_mul]; ring
    rw [e] at nz ⊢
    obtain ⟨n,m⟩ := mul_ne_zero_iff.mp nz
    rw [padicValRat.mul n m]
    have w := sub_ne_zero.mp m
    constructor
    · intro h
      have u := (ih n).1 h
      rw [diffval p (by norm_num) n w (by omega),h,u,min_eq_left base.le,add_zero]
    · intro h
      have u := (ih n).2 h
      have f := diffmin p w
      omega

namespace Chord
variable (c : Chord X Y R j)
include c

theorem formula (p : ℕ) [Fact p.Prime] :
    min (padicValRat p X) (padicValRat p Y) ≤ padicValRat p R ∧
    (padicValRat p X ≠ padicValRat p Y →
      padicValRat p R = min (padicValRat p X) (padicValRat p Y)) := by
  obtain ⟨t,ey,er⟩ := c.form
  have u : t ≠ 0 := by intro h; rw [h,zero_pow (by positivity),mul_zero] at ey; exact c.y.1.ne' ey
  have v : 1-t ≠ 0 := by intro h; rw [h,zero_pow (by positivity),mul_zero] at er; exact c.pos.ne' er
  rw [ey,er,padicValRat.mul c.x.1.ne' (pow_ne_zero _ u),padicValRat.mul c.x.1.ne'
    (pow_ne_zero _ v),padicValRat.pow,padicValRat.pow]
  all_goals
    have m := diffmin p (sub_ne_zero.mp v)
    rw [padicValRat.one] at m
    have hd := (show 0 < (↑(2^j:ℕ):ℤ) by positivity)
    rcases lt_trichotomy (padicValRat p t) 0 with l|l|l
    · rw [diffval p one_ne_zero u (sub_ne_zero.mp v) (by rw [padicValRat.one]; omega),
        padicValRat.one,min_eq_right l.le]
      have := mul_neg_of_pos_of_neg hd l
      omega
    · rw [l,mul_zero,add_zero]
      have := mul_nonneg hd.le (show 0 ≤ padicValRat p (1-t) by omega)
      omega
    · rw [diffval p one_ne_zero u (sub_ne_zero.mp v) (by rw [padicValRat.one]; omega),
        padicValRat.one,min_eq_left l.le,mul_zero,add_zero]
      have := mul_pos hd l
      omega

theorem lift (p : ℕ) [Fact p.Prime] (vx : padicValRat p X = 0) (vr : 0 < padicValRat p R) :
    (padicValRat p 2 = 0 →
      padicValRat p R = (↑(2^j:ℕ):ℤ) * padicValRat p (X-Y)) ∧
    (padicValRat p 2 = 1 →
      padicValRat p R + (↑(2^j:ℕ):ℤ) * j ≤ (↑(2^j:ℕ):ℤ) * padicValRat p (X-Y)) := by
  obtain ⟨t,ey,er⟩ := c.form
  have v : 1-t ≠ 0 := by intro h; rw [h,zero_pow (by positivity),mul_zero] at er; exact c.pos.ne' er
  have e : X-Y = X*(1-t^(2^j:ℕ)) := by rw [ey,mul_sub,mul_one]
  have u : 1-t^(2^j:ℕ) ≠ 0 := by intro h; rw [h,mul_zero] at e; exact (sub_ne_zero.mpr c.lt.ne') e
  have h : padicValRat p R = (↑(2^j:ℕ):ℤ) * padicValRat p (1-t) := by
    rw [er,padicValRat.mul c.x.1.ne' (pow_ne_zero _ v),vx,zero_add,padicValRat.pow]
  rw [h] at vr ⊢
  have l := dyadic_lift p (pos_of_mul_pos_right vr (by positivity)) u
  rw [e,padicValRat.mul c.x.1.ne' u,vx,zero_add]
  exact ⟨fun a => by rw [l.1 a],fun a => by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (l.2 a) (by positivity)⟩

theorem same {p : ℕ} [pr : Fact p.Prime] (vr : 0 < padicValRat p R)
    (x y : ZMod p) (hx : Rep X x) (hy : Rep Y y) : x=y := by
  obtain ⟨t,ey,er⟩ := c.form
  have v : 1-t ≠ 0 := by intro h; rw [h,zero_pow (by positivity),mul_zero] at er; exact c.pos.ne' er
  by_cases d : (t.den : ZMod p) = 0
  · have nz : (t.num : ZMod p) ≠ 0 := by
      obtain ⟨a,b,e⟩ := t.isCoprime_num_den
      have z := congrArg (Int.castRingHom (ZMod p)) e
      simp only [map_add,map_mul,map_one,Int.coe_castRingHom,Int.cast_natCast,d] at z
      intro f; simp [f] at z
    have nt : t ≠ 0 := fun f => nz (by simp [f])
    have rt : Rep t⁻¹ (0:ZMod p) := by
      refine ⟨t.den,t.num,fun z => nz (by rw [z,Int.cast_zero]),isUnit_iff_ne_zero.mpr nz,?_,?_⟩
      · push_cast
        rw [← Rat.mul_den_eq_num,inv_mul_cancel_left₀ nt]
      · simp [d]
    have e : X = Y*(t⁻¹)^(2^j:ℕ) := by rw [ey,inv_pow,mul_inv_cancel_right₀ (pow_ne_zero _ nt)]
    have r : R = Y*(t⁻¹ + -1)^(2^j:ℕ) := by
      rw [er,ey,mul_assoc,← mul_pow,mul_add,mul_inv_cancel₀ nt,mul_neg_one,sub_eq_add_neg]
    have one : Rep 1 (1:ZMod p) := by simpa using (Rep.nat (M:=p) 1)
    have z := rep_zero vr
    rw [r] at z
    have w := (hy.mul ((rt.add one.neg).pow (2^j:ℕ))).unique z
    rw [zero_add] at w
    have l := (mul_eq_zero.mp w).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    rw [e] at hx
    simpa [l] using hx.unique (hy.mul (rt.pow (2^j:ℕ)))
  let a := (t.num : ZMod p)/(t.den : ZMod p)
  have rt : Rep t a := by
    refine ⟨t.num,t.den,by exact_mod_cast t.den_ne_zero,?_,?_,?_⟩
    · rw [Int.cast_natCast]; exact isUnit_iff_ne_zero.mpr d
    · rw [Int.cast_natCast,Rat.mul_den_eq_num]
    · rw [Int.cast_natCast]; exact (div_mul_cancel₀ _ d).symm
  have one : Rep 1 (1:ZMod p) := by simpa using (Rep.nat (M:=p) 1)
  have z := rep_zero vr
  rw [er,sub_eq_add_neg] at z
  have w := (hx.mul ((one.add rt.neg).pow (2^j:ℕ))).unique z
  rw [ey] at hy
  rw [hy.unique (hx.mul (rt.pow _))]
  rcases mul_eq_zero.mp w with l|l
  · simp [l]
  have e := eq_zero_of_pow_eq_zero l
  rw [← sub_eq_add_neg,sub_eq_zero] at e
  rw [← e,one_pow,mul_one]

end Chord

end ThreeFours.NinetyOne.Geo
