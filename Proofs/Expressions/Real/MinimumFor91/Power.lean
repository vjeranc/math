import Proofs.Expressions.Real.MinimumFor91.Band

namespace ThreeFours.NinetyOne.Geo
open Nat hiding log
open QDomain Cancel QDomain.Growth
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
variable {n m k a i j d b : ℕ} {X Y R Z q : ℚ}

theorem fresh (ha : Wrote a) (hb : Wrote b) (l : a < b) :
    ∃ t : ℕ, t.Prime ∧ a < t ∧ t ≤ b := by
  obtain ⟨t,pr,u,v⟩ := Nat.exists_prime_lt_and_le_two_mul a (by have := ha.2; omega)
  have := digit_gap hb.1 ha.1 hb.2 l
  exact ⟨t,pr,u,by omega⟩

theorem large_unit {t : ℕ} [ _pr : Fact t.Prime] (ht : 265 < t) :
    padicValRat t (91:ℚ) = 0 := by
  have f : ¬ t ∣ 91 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 91) h; omega
  rw [← Nat.cast_ofNat (R:=ℚ) (n:=91),padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd f]; rfl

theorem absent {t : ℕ} [pr : Fact t.Prime] (ht : a < t) : padicValRat t a.factorial = 0 := by
  have f : ¬ t ∣ a.factorial := mt (Nat.Prime.dvd_factorial pr.out).mp ht.not_ge
  rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd f]; rfl

theorem present (x : Ray X a i) {t : ℕ} [pr : Fact t.Prime] (ht : t ≤ a) : 0 < padicValRat t X := by
  rw [x.eq,padicValRat.of_nat]
  have z := (path_big x.base.2 i).1
  have dv := (Nat.dvd_factorial pr.out.pos ht).trans (path_dvd x.base.2 i)
  have := (dvd_iff_padicValNat_ne_zero (show path a i ≠ 0 by omega)).mp dv
  omega

/-- All the factors up to the seed survive at every later point. -/
def Full (U : ℚ) (b : ℕ) := ∀ t : ℕ, ∀ [Fact t.Prime], 265 < t → t ≤ b → 0 < padicValRat t U

theorem outer_peak (z : Ray Z a i) (hb : Wrote b) (l : a < b)
    (link : Linked R (Z^d)) (hr : 0 < R) (nz : 0 < Z) (f : Full R b) :
    ∃ n, Peak Z a n := by
  rcases z.classify with e|e
  · obtain ⟨t,pr,u,v⟩ := fresh z.base hb l
    let : Fact t.Prime := ⟨pr⟩
    have big := z.base.2.trans_lt u
    have h := f t big v
    rw [link.zero hr (pow_pos nz _) (large_unit big),padicValRat.pow,e,absent u,mul_zero] at h
    omega
  exact e

structure Parallel (X Z : ℚ) (u v : ℤ) : Prop where
  left : 0 < u
  right : 0 < v
  level : u*p X = v*p Z
  height : (u:ℝ)*J X = (v:ℝ)*J Z
  large : ∀ t : ℕ, ∀ [Fact t.Prime], 265 < t → u * padicValRat t X = v * padicValRat t Z
  seven : u * padicValRat 7 X ≠ v * padicValRat 7 Z

variable {u v : ℤ}

theorem Parallel.symm (h : Parallel X Z u v) : Parallel Z X v u :=
  ⟨h.right,h.left,h.level.symm,h.height.symm,fun t _ b => (h.large t b).symm,h.seven.symm⟩

theorem Parallel.distinct (h : Parallel X Z u v) (x : Ray X b j) (z : Ray Z a i) : b ≠ a := by
  rintro rfl
  have e := h.level
  rw [x.values.1,z.values.1] at e
  have ne : (f199 b:ℤ) ≠ 0 := by have := f199_bounds b; have := x.base.2; omega
  have uv := mul_right_cancel₀ ne e
  apply h.seven
  rw [uv,x.values.2.2.1,z.values.2.2.1]

theorem Parallel.right_peak (h : Parallel X Z u v) (x : Ray X b j) (z : Ray Z a i)
    (l : a < b) : ∃ n, Peak Z a n := by
  rcases z.classify with e|e
  · obtain ⟨t,pr,s,w⟩ := fresh z.base x.base l
    let : Fact t.Prime := ⟨pr⟩
    have g := h.large t (z.base.2.trans_lt s)
    rw [e,absent s,mul_zero] at g
    exact ((mul_pos h.left (present x w)).ne' g).elim
  exact e

theorem Parallel.impossible (h : Parallel X Z u v) (x : Ray X b j) (z : Ray Z a i)
    (y : Peak Z a n) : False := by
  have up : (0:ℝ) < u := by exact_mod_cast h.left
  have vp : (0:ℝ) < v := by exact_mod_cast h.right
  let r : ℝ := v/u
  have pos : 0 < r := div_pos vp up
  have eq : J X = r*J Z := by
    unfold r
    rw [div_mul_eq_mul_div,eq_div_iff up.ne',mul_comm]
    exact h.height
  have scale : (f199 b:ℝ) = r*f199 a := by
    have f := h.level
    rw [x.values.1,z.values.1] at f
    unfold r
    rw [div_mul_eq_mul_div,eq_div_iff up.ne',mul_comm]; exact_mod_cast f
  have s := ratioP z.base x.base pos (by rw [scale]; nlinarith [Nat.cast_nonneg (α:=ℝ) (f199 a)])
    (by rw [← scale]; linarith [Nat.cast_nonneg (α:=ℝ) (f199 b)])
  rcases x.classify with e|⟨m,t⟩
  · rw [e] at eq
    exact peak_factor y z.base x.base pos s eq
  have g := peak_peak y t z.base x.base pos s eq
  exact h.distinct x z (eq_of_P x z (by rw [g]))

theorem no_link_power (z : Digit Z) (hz : 0 < p Z) (x : Digit X) (hr : 0 < R)
    (h : Linked R (Z^d)) (hd : 0 < d) {u : ℕ} (hu : 0 < u) (f : R^u = X^v) : False := by
  have lead := h.high hr z.1 hz hd
  have pwr (t : ℕ) [Fact t.Prime] :
      v*padicValRat t X = (u:ℤ)*padicValRat t R := by
    rw [← padicValRat.zpow,← padicValRat.pow,f]
  have pos : 0 < v*p X := (pwr 199).symm ▸ (mul_pos (by positivity : 0 < (u:ℤ)) lead)
  have vp := pos_of_mul_pos_left pos (level x.2).nonneg.1
  have xp := pos_of_mul_pos_right pos vp.le
  have cmp : Parallel X Z v (u*d) := by
    refine ⟨vp,by positivity,?_,?_,?_,?_⟩
    · unfold p
      rw [pwr,h.zero hr (pow_pos z.1 _) (by decide +kernel),padicValRat.pow,mul_assoc]
    · have l := congrArg J f
      rw [J_pow,J_zpow,h.height hr (pow_pos z.1 _),J_pow] at l
      rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,mul_assoc,l]
    · intro t _ ht
      rw [pwr,h.zero hr (pow_pos z.1 _) (large_unit ht),padicValRat.pow,mul_assoc]
    · rw [pwr,mul_assoc,← padicValRat.pow (q:=Z)]
      exact fun e => h.seven hr (pow_pos z.1 _) (mul_left_cancel₀ (by positivity : (u:ℤ) ≠ 0) e)
  obtain ⟨b,j,xx⟩ := ray x xp
  obtain ⟨a,i,zz⟩ := ray z hz
  rcases lt_or_gt_of_ne (cmp.distinct xx zz) with lt|lt
  · obtain ⟨_,r⟩ := cmp.symm.right_peak zz xx lt
    exact cmp.symm.impossible zz xx r
  obtain ⟨_,r⟩ := cmp.right_peak xx zz lt
  exact cmp.impossible xx zz r

end ThreeFours.NinetyOne.Geo
