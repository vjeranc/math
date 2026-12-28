import Math.ThreeFours.AdditiveCut
import Math.ThreeFours.DerangementSieve
import Math.ThreeFours.PowerAxes
import Math.ThreeFours.Translation

set_option autoImplicit false

namespace ThreeFours.QDomain.DSet
open Nat Checks Depth
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
def ps := [16,11,13,17,23,31,37,41,43,61,73,109,113,131,193]
def c : Chart := ⟨ps,eval% edges ps,eval% targets ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem good : c.Good := by decide +kernel
abbrev M := c.M
abbrev V := ZMod M
local notation "D" => numDerangements

open DerangementMasks (orient)

def masks : List (ℕ × ℕ) := eval% DerangementMasks.masks ps
def allowed (x : V) : Bool := DerangementMasks.allowed masks x

theorem image (m : ℕ) : allowed (orient m (D m : V)) = true :=
  DerangementMasks.image (M := M) (ms := masks) (by decide) (by decide +kernel) m

theorem finite : ∀ t ∈ c.ts, ∀ z ∈ c.mag,
    Der.Rejects allowed ((t:V)+z) ∧ Der.Rejects allowed ((t:V)-z) := by decide +kernel

theorem excludes {L k m s : ℕ} {Z B : ℚ} (hl : 9 ≤ L) (hz : Atom Z) (hb : 0 < B)
    (sg : |B| = |(Family.N L:ℚ)^(2^k:ℕ)+Z|) (e : B^(2^s:ℕ) = (D m:ℚ)) : False :=
  Der.excludes good.1 (good.hit hl k) (by decide) (image m) finite hz hb sg e

end ThreeFours.QDomain.DSet

/-! No final addition or subtraction can produce a target after the
rational reduction. The bound is uniform in both root depths. -/
namespace ThreeFours.QDomain
local instance prime199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance prime59 : Fact (Nat.Prime 59) := ⟨by decide⟩

namespace Table

theorem EitherSign.pair {T Z B : ℚ} (e : EitherSign B T Z) (hz : Digit Z)
    (ht : 0 < T) (hb : 0 < B) (pt : p T = 0) (rt : 0 < r T) :
    0 ≤ p B ∧ (0 < p B → r B = 0) := by
  obtain ⟨z,w,eq⟩ := e.cut hz
  rw [abs_of_pos hb] at eq
  have nz : T+z ≠ 0 := abs_ne_zero.mp (eq ▸ hb.ne')
  have lv := level w
  unfold p r at *
  rw [eq,val_abs,val_abs]
  have low := padicValRat.min_le_padicValRat_add (p:=199) nz
  have h := lv.nonneg
  refine ⟨by omega,fun big => ?_⟩
  by_cases z0 : z = 0
  · rw [z0,add_zero,pt] at big; omega
  have sz : padicValRat 199 z = 0 := by
    by_contra v
    rw [padicValRat.add_eq_of_lt nz ht.ne' z0 (by omega)] at big
    omega
  have f := lv.zero sz
  rw [padicValRat.add_eq_min nz ht.ne' z0 (by omega)]
  omega

theorem no_ratio {L k s : ℕ} {Z B X Y : ℚ} (hl : 9 ≤ L) (hz : Digit Z) (hb : 0 < B)
    (sg : EitherSign B ((Family.N L:ℚ)^(2^k:ℕ)) Z) (hx : Digit X) (hy : Digit Y)
    (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y) (py : 0 < p Y) : False := by
  have nx := (div_pos_iff_of_pos_right ny).mp ((pow_pos hb (2^s:ℕ)).trans_eq e)
  have ht : 0 < (Family.N L:ℚ)^(2^k:ℕ) :=
    pow_pos (by exact_mod_cast (show 0 < Family.N L from lt_of_le_of_lt (Nat.zero_le _) (Family.grows L))) _
  have pt := (show Outer (Family.N L) ((Family.N L:ℚ)^(2^k:ℕ)) from
    ⟨k,abs_of_pos ht⟩).hit.values (family_test hl)
  have rt : 0 < r ((Family.N L:ℚ)^(2^k:ℕ)) := by
    unfold r
    rw [padicValRat.pow,padicValRat.of_nat]
    have := (family_test hl).high
    positivity
  obtain ⟨p0,p1⟩ := sg.pair hz ht hb pt.1 rt
  have a : (↑(2^s:ℕ):ℤ)*p B = p X - p Y := by
    unfold p
    rw [← padicValRat.pow,e,padicValRat.div nx.ne' ny.ne']
  have b : (↑(2^s:ℕ):ℤ)*r B = r X - r Y := by
    unfold r
    rw [← padicValRat.pow,e,padicValRat.div nx.ne' ny.ne']
  rcases p0.eq_or_lt with h|h
  · rw [← h,mul_zero] at a
    exact HSet.same hl hz hb sg hx hy ny e py (by omega)
  have u := mul_pos (by positivity : 0 < (↑(2^s:ℕ):ℤ)) h
  have := (level hy.2).strict (level hx.2) (by omega)
  rw [p1 h,mul_zero] at b
  omega

end Table
end ThreeFours.QDomain

/-! ## Entries of the rational shadow -/
namespace ThreeFours.QDomain.Growth
open Cancel
set_option maxHeartbeats 800000
variable {L s : ℕ} {T B Z X Y : ℚ}

theorem distinct_sum (t : Aim L T) (hz : Table.Digit Z) (nz : 0 < Z) (nb : 0 < B)
    (scale : Table.Scale T Z B) (hx : Table.Digit X) (hy : Table.Digit Y)
    (lt : Y < X) (ny : 0 < Y) (eq : Table.EitherSign (B^(2^s:ℕ)) X Y) : False := by
  obtain ⟨m,z⟩ := entry hz nz
  obtain ⟨a,x⟩ := entry hx (ny.trans lt)
  obtain ⟨b,y⟩ := entry hy ny
  let d : ℕ := 2^s
  have hd : 1 ≤ d := by unfold d; exact Nat.one_le_pow _ _ (by decide)
  have e : B^d=X+Y ∨ B^d=X-Y := by
    unfold Table.EitherSign at eq
    rwa [abs_of_pos (add_pos x.pos ny),abs_of_pos (sub_pos.mpr lt)] at eq
  have f := sum_bounds x y lt e
  have h := lower t hz z nb hd scale f.1
  have bpos := pow_pos nb d
  have ha := first_size t x hd h.1 (denom f.1 bpos).2.2.2 f.2.2
  have u : 4 ≤ d*V T/2 := by
    have dp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have tv := t.size.2.trans t.many
    nlinarith
  exact final_gap t x z ha hd (s:=s) rfl (cancellation x y hx hy ha lt u e bpos h) f.2 nb scale

theorem sum_order (t : Aim L T) (hz : Table.Digit Z) (nz : 0 < Z) (nb : 0 < B)
    (scale : Table.Scale T Z B) (hx : Table.Digit X) (hy : Table.Digit Y)
    (lt : Y ≤ X) (eq : Table.EitherSign (B^(2^s:ℕ)) X Y) : False := by
  have f := pow_pos nb (2^s:ℕ)
  have nx : 0 < X := by
    by_contra! h
    obtain rfl : X = 0 := by linarith [hx.1]
    obtain rfl : Y = 0 := by linarith [hy.1]
    rcases eq with e|e <;> simp at e <;> exact nb.ne' e
  rcases hy.1.eq_or_lt with h|h
  · have one : Table.Digit 1 := ⟨by norm_num,by simpa [Atom] using one_digit_one⟩
    apply no_pair t hz nz nb scale hx one nx zero_lt_one (s:=s)
    left
    rcases eq with e|e <;> simpa only [← h,add_zero,sub_zero,abs_of_pos nx,mul_one] using e
  rcases lt.eq_or_lt with rfl|l
  · have two : Table.Digit 2 := ⟨by norm_num,by have rt := four.sqrt (by norm_num); norm_num [Atom] at rt ⊢; exact rt⟩
    apply no_pair t hz nz nb scale two hy (by norm_num) h (s:=s)
    left
    rcases eq with e|e
    · rw [e,abs_of_pos (by linarith),two_mul]
    rw [sub_self,abs_zero] at e
    exact (f.ne' e).elim
  exact distinct_sum t hz nz nb scale hx hy l h eq

theorem no_sum (t : Aim L T) (hz : Table.Digit Z) (nz : 0 < Z) (nb : 0 < B)
    (scale : Table.Scale T Z B) (hx : Table.Digit X) (hy : Table.Digit Y)
    (eq : Table.EitherSign (B^(2^s:ℕ)) X Y) : False := by
  rcases le_total Y X with l|l
  · exact sum_order t hz nz nb scale hx hy l eq
  apply sum_order t hz nz nb scale hy hx l (s:=s)
  rcases eq with e|e
  · exact .inl (by rwa [add_comm])
  · exact .inr (by rwa [abs_sub_comm])

end ThreeFours.QDomain.Growth
/-! ## The rational projection misses both types of translates -/

namespace ThreeFours.QDomain.Table
open Growth
local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
variable {a b x y u T Z B : ℚ} {n s : ℕ}

open SingleDigit (magnitude_digit)

private theorem signs (x y : ℚ) : EitherSign |x+y| |x| |y| := by
  simpa only [EitherSign, abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y))]
    using SingleDigit.signs x y

private theorem scale (h : Join n x y) (t : Test n) :
    ∃ k : ℕ, Scale ((n:ℚ)^(2^k:ℕ)) |x| |y| := by
  obtain ⟨nx,ny⟩ := h.ne t
  rcases h with ⟨k,e⟩|⟨k,e⟩|⟨k,e⟩
  · exact ⟨k,.inl (by rw [← e,abs_mul,mul_comm])⟩
  · rw [abs_div] at e
    exact ⟨k,.inr (.inr ((div_eq_iff (abs_ne_zero.mpr ny)).mp e))⟩
  · rw [abs_div] at e
    exact ⟨k,.inr (.inl ((div_eq_iff (abs_ne_zero.mpr nx)).mp e))⟩

private theorem lift_power (b : ℚ) (h : 0 ≤ u) (pow : u^b.den = a^b.num)
    (e : |u| = |y|^(2^s:ℕ)) : Power |y| a := by
  refine ⟨b.num,(2^s:ℕ)*b.den, Nat.mul_pos (by positivity) b.den_pos,?_⟩
  rw [pow_mul,← e,abs_of_nonneg h,pow]

/-- A shadow point cannot lie on a translated or rescaled target. -/
theorem no_cut {L : ℕ} (hl : A 6 ≤ L) : ¬ Cut (Family.N L) := by
  have low : 9 ≤ L := by have := (aim hl 0).vast; omega
  have t := family_test low
  rintro ⟨x,y,wx,wy,h|h⟩
  · have ny : y ≠ 0 := by
      intro z
      rw [z,add_zero] at h
      exact h.hit.not_level t (level wx)
    obtain ⟨k,eq⟩ := h
    obtain ⟨s,z,X,Y,wz,out,hx,hy,pos,d,py⟩ := high_quotient
      (Sieve.ok.hit low k) (QuotientSieve.ok.hit low k)
      (fun {_ _ _ _} => DSet.excludes low) wx wy ny eq
    have sg := signs ((Family.N L:ℚ)^(2^k:ℕ)) z
    rw [abs_of_nonneg (by positivity : 0 ≤ (Family.N L:ℚ)^(2^k:ℕ)),← out] at sg
    exact no_ratio (s:=s) low (magnitude_digit wz) (abs_pos.mpr ny) sg hx hy pos d py
  obtain ⟨s,u,g,e⟩ := wy
  obtain ⟨nx,ny⟩ := h.ne t
  obtain ⟨k,out⟩ := scale h t
  have d := magnitude_digit wx
  have a := aim hl k
  have nu : u ≠ 0 := abs_ne_zero.mp (e.trans_ne (pow_ne_zero _ (abs_ne_zero.mpr ny)))
  have px := abs_pos.mpr nx
  have py := abs_pos.mpr ny
  cases g with
  | lit g =>
    have v : p u = 0 ∧ r u = 0 := by
      rcases lit_two g with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have vv : P (|y|^(2^s:ℕ)) = 0 ∧ R (|y|^(2^s:ℕ)) = 0 := by
      unfold p r at v
      rw [← e,P,R,p,r,val_abs,val_abs,v.1,v.2]; simp
    obtain ⟨m,z⟩ := entry d px
    obtain ⟨i,_,pz,_,f,_⟩ := measure a d px py out (by positivity : 0 < (2^s:ℕ))
      (by simp [Width,vv.1,vv.2]) z
    rw [vv.1,mul_zero] at f
    exact (mul_pos (by positivity) (P_pos.mpr pz)).ne f
  | fact m | der m =>
    have np : 0 < 2^k := by positivity
    rw [← Nat.cast_pow] at out
    rw [Nat.abs_cast] at e
    apply no_unary (t.pow_two k) (t.bits.trans (dvd_pow_self _ np.ne'))
      ((Der.family low).pow np) (by rwa [Nat.cast_pow]) d px py out (m:=m) _ e.symm
    first | exact .inl rfl | exact .inr rfl
  | sum u v => exact no_sum (s:=s) a d px py out (magnitude_digit u) (magnitude_digit v) (by rw [← e]; exact signs _ _)
  | pow u _ ha hu pow => exact no_power a d px py out ⟨ha.le,u⟩ ha (lift_power _ hu pow e)
  | @mul v w U V =>
    have nv := left_ne_zero_of_mul nu
    have nw := right_ne_zero_of_mul nu
    exact no_pair a d px py out (s:=s) (magnitude_digit U) (magnitude_digit V) (abs_pos.mpr nv)
      (abs_pos.mpr nw) (.inl (by rw [← e,abs_mul]))
  | @div v w U V nw =>
    have nv : v ≠ 0 := by rintro rfl; simp at nu
    exact no_pair a d px py out (s:=s) (magnitude_digit U) (magnitude_digit V) (abs_pos.mpr nv)
      (abs_pos.mpr nw) (.inr (by rw [← e,abs_div]))

end ThreeFours.QDomain.Table

namespace ThreeFours
open QDomain
variable {x y : ℝ} {a b : ℚ} {n L k : ℕ}

theorem Family.cycle109 (L k : ℕ) : Cycle109 ((N L : ZMod 109)^(2^k : ℕ)) := by
  induction k with
  | zero =>
    have h : N L % 109 = 45 := (at_test L (p := 109) (by decide)).1.trans (by decide +kernel)
    rw [pow_zero,pow_one,← ZMod.natCast_mod,h]
    left
    decide
  | succ k ih => rw [pow_succ,pow_mul]; exact ih.sq

private theorem Family.forbid_inner (h : 0 < L) (k : ℕ) :
    NoInnerSum (N L ^ (2^k:ℕ)) := by
  have t := (target h).pow_two k
  have pos : 0 < N L ^ (2^k:ℕ) := by have := t.large; omega
  have hc : Cycle109 (N L ^ (2^k:ℕ) : ℕ) := by rw [Nat.cast_pow]; exact cycle109 L k
  intro j x u v hx hi hu hv
  exact no_irrational_inner_sum pos t.separated.1 hc hx hi hu hv

/-- Additive translates of the target intersect the two-digit set only
at rational points. This test needs a single projection of A₂. -/
theorem A₂.translate (sc : Schanuel) (h : 0 < L)
    (hx : Writes 1 x) (hy : A₂ y) (e : x+y = (Family.N L:ℝ)^(2^k:ℕ)) : Cut (Family.N L) := by
  exact translated_cut sc (h.trans (Family.grows L)) (Family.forbid_inner h k) hx hy e

theorem A₂.shift (sc : Schanuel) (h : 0 < L) (hx : Writes 1 x) (hy : A₂ y)
    (e : |x+y| = (Family.N L:ℝ)^(2^k:ℕ)) : Cut (Family.N L) := by
  exact shift_cut sc (h.trans (Family.grows L)) (Family.forbid_inner h k) hx hy e

end ThreeFours

namespace ThreeFours.QDomain.Axis
variable {L : ℕ} {x y : ℝ} {a : ℚ}
local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩

/-- A nonzero rational share of an irrational value on the target line,
if writable with one digit, has positive valuation at 199. -/
theorem share (t : Test (Family.N L)) (h : Axis (Family.N L) y) (iy : Irrational y)
    (w : Writes 1 x) (nx : x ≠ 0) (e : x = y*(a:ℝ)) : 0 < p a := by
  have na : a ≠ 0 := by intro ha; apply nx; simp [e,ha]
  obtain ⟨j,X,m,hx,odd,f⟩ := h.odd_share t.targetScale iy (a:=a) (by rw [← e]; exact w) na
  have n0 := t.targetScale.positive.ne'
  have high : Odd (r X) := by
    unfold r
    rw [f,padicValRat.mul (zpow_ne_zero _ n0) (pow_ne_zero _ na),
      padicValRat.zpow,padicValRat.pow,padicValRat.of_nat,
      ← Nat.factorization_def _ (by decide : Nat.Prime 59),(Family.valuations L).2]
    have o : Odd (↑(1000*L+1:ℕ):ℤ) := ⟨500*(L:ℤ),by push_cast; ring⟩
    have ev : Even (↑(2^(j+1):ℕ):ℤ) := by
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact Even.pow_of_ne_zero (by decide : Even (2:ℤ)) (by omega)
    exact (odd.mul o).add_even (ev.mul_right _)
  have lev := level hx.2
  have pos : 0 < p X := lev.nonneg.1.lt_of_ne (by
    intro he
    rw [lev.zero he.symm] at high
    exact (by decide : ¬ Odd (0:ℤ)) high)
  unfold p at pos ⊢
  rw [f,padicValRat.mul (zpow_ne_zero _ n0) (pow_ne_zero _ na),padicValRat.zpow,
      padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd t.separated.2,
      Int.natCast_zero,mul_zero,zero_add,padicValRat.pow] at pos
  exact pos_of_mul_pos_right pos (by positivity)

theorem atom (t : Test (Family.N L)) (u : Atom a) (hit : Hit (Family.N L) a) : False :=
  hit.not_level t (level u)

theorem sum (t : Test (Family.N L)) (wa : Writes 1 x) (wb : Writes 1 y)
    (h : Axis (Family.N L) (x+y)) : False := by
  rcases h.sum_cases t.targetScale wa wb (one t.targetScale (atom t)) with
      ⟨_,_,u,v,hit⟩|⟨irr,a,b,na,nb,eq,ea,eb⟩
  · exact hit.sum t u v
  have u := share t h irr wa (by rw [ea]; exact mul_ne_zero irr.ne_zero (by exact_mod_cast na)) ea
  have v := share t h irr wb (by rw [eb]; exact mul_ne_zero irr.ne_zero (by exact_mod_cast nb)) eb
  have bad := lt_of_lt_of_le (lt_min u v) (padicValRat.min_le_padicValRat_add
    (show a+b ≠ 0 by rw [eq]; decide))
  rw [eq,padicValRat.one] at bad
  exact lt_irrefl _ bad

end ThreeFours.QDomain.Axis

namespace ThreeFours.QDomain.Axis
open Table Growth
variable {n L : ℕ} {x y z : ℝ} {X Y : ℚ}

/-- Two one-digit values and an arbitrary power. Either orientation of
the target reduces to the very same logarithmic gap estimate. -/
theorem monomial (hl : A 6 ≤ L) (hx : Digit X) (px : 0 < X)
    (hy : Digit Y) (py : 0 < Y) (j : ℤ)
    (h : Hit (Family.N L) (X*Y^j)) : False := by
  obtain ⟨k,hk,e⟩ := h.positive_or_inverse
  rw [abs_of_pos (by positivity)] at e
  have t := aim_any hl hk
  rcases e with e|e
  · exact no_power t hx px (by positivity : 0 < Y^j)
      (.inl (e.symm.trans (mul_comm _ _))) hy py ⟨j,1,by decide,pow_one _⟩
  have v : Y^(-j) = (Family.N L:ℚ)^k * X := by
    have := t.pos
    rw [zpow_neg]
    apply inv_injective
    rw [inv_inv,mul_inv,← e]
    field_simp
  exact no_power t hx px (by positivity : 0 < Y^(-j))
    (.inr (.inl v)) hy py ⟨-j,1,by decide,pow_one _⟩

theorem product (hl : A 6 ≤ L) (wx : Writes 1 x) (wy : Atom Y)
    (f : Factor x Y z) (h : Axis (Family.N L) z) : False := by
  have t := family_test (L:=L) (by have := (aim hl 0).vast; omega)
  obtain ⟨nx,ny⟩ := f.nz (h.nonzero t.targetScale.large).1
  obtain ⟨k,X,hx,px,ex⟩ := digit wx nx
  have py : 0 < |Y| := abs_pos.mpr (by exact_mod_cast ny)
  have hy : Digit |Y| := ⟨py.le,by rw [Atom,Rat.cast_abs]; exact wy.real.abs⟩
  let d := 2^k
  have f' : Factor (X:ℝ) ((|Y|^d:ℚ):ℝ) (|z|^d) := by
    rw [Rat.cast_pow,Rat.cast_abs,ex]
    have g : Factor |x| |(Y:ℝ)| |z| := by
      rcases f with rfl|rfl|rfl
      · exact .inl (abs_mul _ _)
      · exact .inr (.inl (abs_div _ _))
      · exact .inr (.inr (abs_div _ _))
    exact g.pow _
  have g : Axis (Family.N L) (|z|^d) := by
    rw [← abs_pow]; simpa [Axis] using h.power (show 0 < d by unfold d; positivity)
  have u : ∃ m : ℤ, Axis (Family.N L) ((X*|Y|^m:ℚ):ℝ) := by
    rcases f' with a|a|a
    · exact ⟨↑(2^k:ℕ),by rw [zpow_natCast,Rat.cast_mul,← a]; exact g⟩
    · exact ⟨-↑(2^k:ℕ),by rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,Rat.cast_div,← a]; exact g⟩
    · exact ⟨-↑(2^k:ℕ),by rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,Rat.cast_div,
                                ← inv_div,← a]; exact g.inv⟩
  obtain ⟨m,hm⟩ := u
  exact monomial hl hx px hy py m (hm.rational t.targetScale)

end ThreeFours.QDomain.Axis

namespace ThreeFours
open QDomain

theorem familyAxisExclusion {L : ℕ} (hl : A 6 ≤ L) (t : Test (Family.N L)) :
    AxisExclusion t.targetScale where
  atom := Axis.atom t
  literal := fun l h => h.literal (lt_trans (by decide) t.large) t.large.ne' l
  unary := t.not_power
  sum := Axis.sum t
  scale := Axis.product hl

/-! ## The separation theorem at grade three -/

/-- All operations, in both orders. The two-digit operand ranges over
the full inverse image A₂, including arbitrary factorials and derangements. -/
theorem A₂.separate (sc : Schanuel) {L k : ℕ} (hl : A 6 ≤ L)
    {x y : ℝ} (hx : Writes 1 x) (hy : A₂ y) :
    ¬ Last x y ((Family.N L:ℝ)^(2^k:ℕ)) := by
  have low : 9 ≤ L := by have := (Growth.aim hl 0).vast; omega
  have t := family_test low
  have h : 0 < L := by omega
  have noPower := (familyAxisExclusion hl t).powers sc hx hy
    (by positivity : 0 < 2^k)
  have eliminate : ¬ RationalCases (Family.N L) := by
    rintro (r|⟨j,a,b,u,i,v,f⟩)
    · exact Table.no_cut hl r
    obtain ⟨_,_,_,_,_,_,_,_,_,u,v,z,s,rel⟩ :=
      Cancel.to_entries ((Nat.zero_le _).trans_lt (Family.grows L)) u i v f
    exact Cancel.no_relation_from ((A_mono (by decide : 6 ≤ 6)).trans hl) (k := j) u v z s rel
  rintro (ar|e|e)
  · exact eliminate (arithmetic sc (h.trans (Family.grows L)) (Family.forbid_inner h k) hx hy ar)
  · exact noPower.1 e
  exact noPower.2 e

theorem missing_of_schanuel (sc : Schanuel) {L : ℕ} (h : A 6 ≤ L) :
    ¬Writes 3 (Family.N L) := by
  intro w
  have t := Family.target (L:=L) (by have := (Growth.aim h 0).vast; omega)
  obtain ⟨k,x,y,hx,hy,e⟩ := extract w rfl t (Nat.abs_cast _)
  exact A₂.separate sc h hx (hy.surface rfl) e

theorem infinitely_many_of_schanuel (sc : Schanuel) : InfinitelyManyMissing :=
  fun b => ⟨Family.N (A 6+b), lt_of_le_of_lt (by omega) (Family.grows _),
    missing_of_schanuel sc (by omega)⟩

theorem answer_of_schanuel (sc : Schanuel) : ¬ (∀ n : ℕ, 0 < n → Writes 3 (n:ℝ)) :=
  (infinitely_many_of_schanuel sc).not_universal

end ThreeFours
