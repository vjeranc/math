import Proofs.Expressions.Real.MinimumFor91.Ray

namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel Checks
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
variable {X Y Z q Q B : ℚ} {k d a i j : ℕ}

theorem rep_zero {p : ℕ} [hp : Fact p.Prime] (h : 0 < padicValRat p q) :
    Rep q (0:ZMod p) := by
  have d := Rat.num_or_den_zero_padicVal q hp.out
  unfold padicValRat at h
  have pos : 0 < padicValInt p q.num := by omega
  have z : padicValNat p q.den = 0 := by omega
  have nz : ¬ p ∣ q.den := fun e => (dvd_iff_padicValNat_ne_zero q.den_ne_zero).mp e z
  refine ⟨q.num,q.den,by exact_mod_cast q.den_ne_zero,?_,?_,?_⟩
  · rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (hp.out.coprime_iff_not_dvd.mpr nz).symm
  · rw [Int.cast_natCast,Rat.mul_den_eq_num]
  rw [zero_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  exact padicValNat.dvd_of_ne_zero pos.ne'

theorem target_mod (k : ℕ) : ∃ t : ZMod 11, Rep (T k) t ∧ (t=3 ∨ t=9 ∨ t=4 ∨ t=5) := by
  induction k with
  | zero =>
    exact ⟨3,by simpa [T,show (91:ZMod 11)=3 by decide] using Rep.nat (M:=11) 91,.inl rfl⟩
  | succ k ih =>
    obtain ⟨t,r,u⟩ := ih
    refine ⟨t*t,?_,?_⟩
    · rw [← Tpow,pow_one,sq]; exact r.mul r
    · rcases u with rfl|rfl|rfl|rfl <;> decide

theorem mod11 (h : Rep (T k) (1:ZMod 11) ∨ Rep (T k) (-1:ZMod 11)) : False := by
  obtain ⟨t,h1,f⟩ := target_mod k
  rcases h with e|e <;> rw [h1.unique e] at f <;> revert f <;> decide

/-- The factor containing the power of 91 may be on either side. -/
def Linked (X Y : ℚ) : Prop := ∃ k, X = T k * Y ∨ Y = T k * X

theorem Linked.symm (h : Linked X Y) : Linked Y X := by
  obtain ⟨k,e⟩ := h; exact ⟨k,e.symm⟩

theorem Linked.zero {p : ℕ} [Fact p.Prime] (h : Linked X Y) (hx : 0 < X) (hy : 0 < Y)
    (e : padicValRat p (91:ℚ) = 0) : padicValRat p X = padicValRat p Y := by
  obtain ⟨k,h|h⟩ := h
  all_goals rw [h,padicValRat.mul (Tpos _).ne' (by positivity),T,padicValRat.pow,e,mul_zero,zero_add]

theorem Linked.p_eq (h : Linked X Y) (hx : 0 < X) (hy : 0 < Y) : p X = p Y :=
  h.zero hx hy (by decide +kernel)

theorem Linked.two (h : Linked X Y) (hx : 0 < X) (hy : 0 < Y) : padicValRat 2 X = padicValRat 2 Y :=
  h.zero hx hy (by decide +kernel)

theorem Linked.eleven (h : Linked X Y) (hx : 0 < X) (hy : 0 < Y) : padicValRat 11 X = padicValRat 11 Y :=
  h.zero hx hy (by decide +kernel)

theorem Linked.g_eq (h : Linked X Y) (hx : 0 < X) (hy : 0 < Y) : G X = G Y := by
  rw [G,G,h.two hx hy,h.eleven hx hy]

theorem Linked.seven (h : Linked X Y) (hx : 0 < X) (hy : 0 < Y) : padicValRat 7 X ≠ padicValRat 7 Y := by
  obtain ⟨k,h|h⟩ := h
  all_goals
    rw [h,padicValRat.mul (Tpos _).ne' (by positivity),T,padicValRat.pow,
      show padicValRat 7 (91:ℚ)=1 by decide +kernel,mul_one]
    have : 0 < (↑(2^k:ℕ):ℤ) := by positivity
    omega

theorem Linked.no_unit (h : Linked X Y) (hy : 0 < Y) (f : Rep (X/Y) (1:ZMod 11)) : False := by
  obtain ⟨k,h|h⟩ := h
  · rw [h,mul_div_cancel_right₀ _ hy.ne'] at f
    exact mod11 (.inl f)
  have nx : X ≠ 0 := by intro z; rw [z,mul_zero] at h; exact hy.ne' h
  obtain ⟨t,e,m⟩ := target_mod k
  have g := f.mul e
  rw [div_mul_eq_mul_div,mul_comm X,← h,div_self hy.ne',one_mul] at g
  exact mod11 (.inl (by rwa [← g.unique (by simpa using Rep.nat (M:=11) 1 : Rep 1 (1:ZMod 11))]))

theorem linked (hz : 0 < Z) (l : 0 < p Z) (hx : 0 < X) (hx0 : 0 ≤ p X)
    (e : Relation (T k) X Z) : Linked X Z := by
  rcases e with e|e
  · have f := congrArg p e
    unfold p T at f
    rw [padicValRat.pow,show padicValRat 199 (91:ℚ)=0 by decide +kernel,
      mul_zero,padicValRat.mul hx.ne' hz.ne'] at f
    unfold p at l hx0
    omega
  exact ⟨k,e⟩

theorem Linked.power (h : Linked X Y) (s : ℕ) : Linked (X^(2^s:ℕ)) (Y^(2^s:ℕ)) := by
  obtain ⟨k,h|h⟩ := h
  · exact ⟨k+s,.inl (by rw [h,mul_pow,Tpow])⟩
  exact ⟨k+s,.inr (by rw [h,mul_pow,Tpow])⟩

theorem Linked.high (h : Linked X (Z^d)) (hx : 0 < X) (hz : 0 < Z) (l : 0 < p Z) (hd : 0 < d) :
    0 < p X := by
  rw [h.p_eq hx (pow_pos hz _)]
  unfold p at *
  rw [padicValRat.pow]; positivity

theorem lower7 (x : Digit X) (y : Digit Y) (h : 0 < p X) (f : p X < p Y) :
    padicValRat 7 X < padicValRat 7 Y := by
  obtain ⟨a,i,u⟩ := ray x h
  obtain ⟨b,j,v⟩ := ray y (h.trans f)
  rw [u.values.1,v.values.1] at f
  rw [u.values.2.2.1,v.values.2.2.1]
  apply v_mono u.base v.base
  by_contra! e
  rcases e.eq_or_lt with rfl|l
  · omega
  have := seed_gap v.base.1 u.base.1 v.base.2 l
  omega

end ThreeFours.NinetyOne.Geo
