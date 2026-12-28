import Math.ThreeFours.PowerAxes
import Math.ThreeFours.Exclusion
import VerifiedSchanuel

/-!
# Reducing the problem for 91

`two` proves that two 4s cannot reach 91. More generally, `off_axis`
excludes the entire rational power axis of 91 from A₂. The original
real grammar is unchanged. For three 4s, `reduction` removes literal,
factorial, derangement and power endings. The theorem `translate`
forces a final additive split to have rational operands, even in the
presence of two independent square-root depths.

`rational_obstruction` gives necessary conditions. The full proof
of impossibility with three 4s concludes in Result.lean.
-/

/-! A finite obstruction to the line of rational powers of 91. -/
namespace ThreeFours.NinetyOne
open QDomain QDomain.Checks QDomain.Depth QDomain.Table
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def ps := [2,169,23,31]
private def c : Chart := ⟨ps,eval% edges ps,[],
    eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
private theorem cl : c.Closed := by decide +kernel
private abbrev R := ZMod c.M
private def ts : List ℕ := eval% close (fun x => x*91%c.M) 12 [91]

private theorem loop : 91 ∈ ts ∧ ∀ t ∈ ts, t*91%c.M ∈ ts := by decide +kernel

/-- All positive powers of 91 are covered. -/
private theorem here {k : ℕ} (hk : 0 < k) : ∃ t ∈ ts, (91:R)^k = t := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|h
    · exact ⟨91,loop.1,by norm_num⟩
    obtain ⟨t,mt,e⟩ := ih h
    exact ⟨_,loop.2 t mt,by rw [pow_succ,e,ZMod.natCast_mod,Nat.cast_mul]; norm_num⟩

private theorem separated : ∀ t ∈ ts, ∀ a ∈ c.mag, ∀ b ∈ c.mag,
    (a:R)+b ≠ t ∧ (a:R)+b ≠ -t ∧ (a:R)-b ≠ t ∧ (a:R)-b ≠ -t ∧
    (a:R)*b ≠ t ∧ ((a:R) = t*(b:R) → (a:ZMod 31) = 0) := by
  decide +kernel

variable {x y : ℚ} {k : ℕ}
private theorem positive (hk : 0 < k) : 1 < (91:ℚ)^k :=
  one_lt_pow₀ (by norm_num) hk.ne'

private theorem inverse {r : R} (h : Rep x r) (hk : 0 < k)
    (e : |x| = ((91:ℚ)^k)⁻¹) : False := by
  have g : Rep |x| (if 0 ≤ x then r else -r) := by
    split_ifs with l
    · rwa [abs_of_nonneg l]
    rw [abs_of_neg (not_le.mp l)]; exact h.neg
  have z := g.mul ((Rep.nat 91).pow k)
  norm_num only [Nat.cast_ofNat] at z
  rw [e,inv_mul_cancel₀ (by positivity)] at z
  have w := z.reduce (by decide : 13 ∣ c.M)
  rw [map_mul,map_pow,map_ofNat,show (91:ZMod 13)=0 by decide,zero_pow hk.ne',mul_zero] at w
  have u : Rep 1 (1:ZMod 13) := by simpa using (Rep.nat (M:=13) 1)
  exact (by decide : (0:ZMod 13) ≠ 1) (w.unique u)

theorem no_sum (a : Atom x) (b : Atom y) (h : Hit 91 (x+y)) : False := by
  obtain ⟨i,mi,hi⟩ := cl.digit a
  obtain ⟨j,mj,hj⟩ := cl.digit b
  obtain ⟨k,hk,e⟩ := h.positive_or_inverse
  norm_num only [Nat.cast_ofNat] at e
  have plus {u v : ℚ} {r s : R} (w : Rep u r) (z : Rep v s) (f : x+y = u+v) :
      ∃ t ∈ ts, r+s = t ∨ r+s = -(t:R) := by
    have d := w.add z
    rw [← f] at d
    rcases e with e|e
    · obtain ⟨t,mt,ht⟩ := here hk
      have l : Rep ((91:ℚ)^k) (t:R) := by rw [← ht]; simpa using (Rep.nat (M:=c.M) 91).pow k
      rw [← e] at l
      refine ⟨t,mt,?_⟩
      rcases abs_choice (x+y) with f|f <;> rw [f] at l
      · exact .inl (d.unique l)
      exact .inr (d.unique (by simpa using l.neg))
    exact (inverse d hk e).elim
  rcases abs_choice x with u|u <;> rcases abs_choice y with v|v
  · obtain ⟨t,mt,e⟩ := plus hi hj (by rw [u,v])
    exact e.elim (separated _ mt _ mi _ mj).1 (separated _ mt _ mi _ mj).2.1
  · obtain ⟨t,mt,e⟩ := plus hi hj.neg (by rw [u,v,neg_neg])
    rw [← sub_eq_add_neg] at e
    exact e.elim (separated _ mt _ mi _ mj).2.2.1 (separated _ mt _ mi _ mj).2.2.2.1
  · obtain ⟨t,mt,e⟩ := plus hj hi.neg (by rw [u,v,neg_neg,add_comm])
    rw [← sub_eq_add_neg] at e
    exact e.elim (separated _ mt _ mj _ mi).2.2.1 (separated _ mt _ mj _ mi).2.2.2.1
  · obtain ⟨t,mt,e⟩ := plus hi.neg hj.neg (by rw [u,v,neg_neg,neg_neg])
    have g := separated _ mt _ mi _ mj
    rw [← neg_add,neg_eq_iff_eq_neg,neg_inj] at e
    exact e.elim g.2.1 g.1

theorem no_mul (a : Atom x) (b : Atom y) (h : Hit 91 (x*y)) : False := by
  obtain ⟨i,mi,hi⟩ := cl.digit a
  obtain ⟨j,mj,hj⟩ := cl.digit b
  obtain ⟨k,hk,e⟩ := h.positive_or_inverse
  norm_num only [Nat.cast_ofNat] at e
  have w := hi.mul hj
  rw [← abs_mul] at w
  rcases e with e|e
  · obtain ⟨t,mt,ht⟩ := here hk
    have l : Rep ((91:ℚ)^k) (t:R) := by rw [← ht]; simpa using (Rep.nat (M:=c.M) 91).pow k
    rw [e] at w
    exact (separated _ mt _ mi _ mj).2.2.2.2.1 (w.unique l)
  exact inverse w hk (by rw [abs_abs]; exact e)

theorem no_one (a : Atom x) (h : Hit 91 x) : False := by
  have one : Atom 1 := by simpa [Atom] using one_digit_one
  exact no_mul a one (by simpa)

private theorem ratio (a : Atom x) (b : Atom y) (py : 0 < |y|) (hk : 0 < k)
    (e : |x| = (91:ℚ)^k*|y|) : False := by
  obtain ⟨i,mi,hi⟩ := cl.digit a
  obtain ⟨j,mj,hj⟩ := cl.digit b
  obtain ⟨t,mt,ht⟩ := here hk
  have l : Rep ((91:ℚ)^k) (t:R) := by rw [← ht]; simpa using (Rep.nat (M:=c.M) 91).pow k
  have g := l.mul hj
  rw [← e] at g
  have z := (separated _ mt _ mi _ mj).2.2.2.2.2 (hi.unique g)
  have w := hi.project (by decide : 31 ∣ c.M)
  rw [z] at w
  have px : 0 < |x| := by rw [e]; positivity
  have dx : Digit |x| := ⟨px.le,by rw [Atom,Rat.cast_abs]; exact a.real.abs⟩
  have dy : Digit |y| := ⟨py.le,by rw [Atom,Rat.cast_abs]; exact b.real.abs⟩
  have vp (p : ℕ) [Fact (Nat.Prime p)] (v : padicValRat p 91 = 0) :
      padicValRat p |x| = padicValRat p |y| := by
    rw [e,padicValRat.mul (by positivity) py.ne',padicValRat.pow,v,mul_zero,zero_add]
  have same := Growth.tie dx dy (Growth.high dx px w) (vp 199 (by decide +kernel))
    (by unfold Growth.V; rw [vp 2 (by decide +kernel)])
  exact (mul_lt_mul_of_pos_right (positive hk) py).ne (by rw [← e,one_mul,same])

theorem no_div (a : Atom x) (b : Atom y) (h : Hit 91 (x/y)) : False := by
  obtain ⟨k,hk,e⟩ := h.positive_or_inverse
  norm_num only [Nat.cast_ofNat] at e
  rw [abs_div] at e
  have nz : |x|/|y| ≠ 0 := by rcases e with e|e <;> rw [e] <;> positivity
  have nx := (div_ne_zero_iff.mp nz).1
  have ny := (div_ne_zero_iff.mp nz).2
  rcases e with e|e
  · exact ratio a b (lt_of_le_of_ne (abs_nonneg _) ny.symm) hk ((div_eq_iff ny).mp e)
  exact ratio b a (lt_of_le_of_ne (abs_nonneg _) nx.symm) hk
    ((div_eq_iff nx).mp (by rw [← inv_div,e,inv_inv]))

end ThreeFours.NinetyOne

namespace ThreeFours.NinetyOne
open Nat QDomain QDomain.Checks QDomain.Depth
local notation "D" => numDerangements
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def ps91 := [2,7,13]
private def c91 : Chart := ⟨ps91,eval% edges ps91,[],
    eval% frac ps91 2 5,eval% frac ps91 4 9,eval% frac ps91 2 3⟩
private theorem cl91 : c91.Closed := by decide +kernel

/-- On one-digit inputs, 91 divides D m only in one residue class. -/
theorem before {m : ℕ} (w : Writes 1 m) (d : 91 ∣ D m) : m%182 = 1 := by
  have check : ∀ i ∈ c91.mag, 91 ∣ derMod 182 (i%182) → i%182 = 1 := by decide +kernel
  obtain ⟨i,hi,e⟩ := cl91.digit (x:=m) (by simpa [Atom] using w)
  rw [Nat.abs_cast] at e
  have h : m%182 = i%182 := (ZMod.natCast_eq_natCast_iff m i 182).mp ((Rep.nat _).unique e)
  rw [h]
  apply check _ hi
  rw [← h,← der_period _ _ (by decide) (by decide)]
  exact (Nat.dvd_mod_iff (by decide : 91 ∣ 182)).mpr d

theorem der_twist {m : ℕ} (w : Writes 1 m) (g : 6 ≤ m) (d : 91 ∣ D m) :
    ¬ IsSquare (91 * D m) := by
  have e := before w d
  let b := m-2
  have odd : Odd b := Nat.odd_iff.mpr (by unfold b; omega)
  have hj : jacobiSym (-91) b = -1 := by
    rw [jacobiSym.mod_right _ odd,show 4*(-91:ℤ).natAbs = 364 by decide]
    obtain h|h : b%364 = 181 ∨ b%364 = 363 := by unfold b; omega
    · rw [h]; norm_num
    · rw [h]; norm_num
  have dv : b ∣ D m + 1 := by
    rw [Cancel.der_odd (by omega : m%2=1)]
    apply dvd_mul_of_dvd_right
    dsimp [b]
    obtain ⟨i,rfl⟩ : ∃ i, m=i+3 := ⟨m-3,by omega⟩
    change i+1 ∣ D (i+2)
    rw [numDerangements_add_two]
    exact dvd_mul_right _ _
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  rw [Nat.cast_add,Nat.cast_one] at z
  rintro ⟨a,ha⟩
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨(a:ZMod b),?_⟩
  rw [← Nat.cast_mul,← ha,Nat.cast_mul,eq_neg_of_add_eq_zero_left z]
  push_cast
  ring

theorem fact_twist {m : ℕ} (w : Writes 1 m) (d : 91 ∣ m.factorial) :
    ¬ IsSquare (91 * m.factorial) := by
  have d13 := (Nat.Prime.dvd_factorial (by decide : Nat.Prime 13)).mp
    (dvd_trans (by decide : 13 ∣ 91) d)
  by_cases sm : m = 24
  · subst m; decide +kernel
  have lg : 265 ≤ m := by have := w.oneShape.natural.size; omega
  obtain ⟨p,hp,_,v⟩ := prime_once (by omega : 2 ≤ m)
  let : Fact p.Prime := ⟨hp⟩
  have hi : 91 < p := by
    by_contra! h
    have d : 2 ≤ m/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    rw [Nat.factorization_def _ hp,← padicValNat_mul_div_factorial m,padicValNat_factorial_mul] at v
    omega
  rintro ⟨a,e⟩
  have f := congrArg (fun t : ℕ => t.factorization p) e
  rw [Nat.factorization_mul (by decide) (factorial_ne_zero _),Finsupp.add_apply,v,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hi),
      ← sq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at f
  omega

private theorem divides {n : ℕ} (s : IsSquare (91*n)) : 91 ∣ n := by
  obtain ⟨a,e⟩ := s
  have d : 91 ∣ a*a := e ▸ dvd_mul_right _ n
  have dv (p : ℕ) (pr : p.Prime) (pd : p ∣ 91) : p ∣ a :=
    (pr.dvd_mul.mp (dvd_trans pd d)).elim id id
  have h : 91 ∣ a := (show Nat.Coprime 7 13 by decide).mul_dvd_of_dvd_of_dvd
    (dv _ (by decide) (by decide)) (dv _ (by decide) (by decide))
  obtain ⟨k,rfl⟩ := h
  exact ⟨k*k,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 91) (by rw [e]; ring)⟩

/-- The nonzero one-digit rational points miss the square class of 91. -/
theorem no_twist {x : ℚ} (w : Atom x) (p : 0 < x) : ¬ IsSquare (91*x) := by
  have g := magnitude w
  rw [abs_of_pos p] at g
  rcases g with ⟨n,wn,rfl⟩|rfl|rfl|rfl
  · intro h
    have s : IsSquare (91*n) := Rat.isSquare_natCast_iff.mp (by push_cast; exact h)
    have d := divides s
    have pos : 0 < n := by exact_mod_cast p
    have hi : 265 ≤ n := by have := wn.oneShape.natural.size; omega
    obtain ⟨m,wm,u⟩ := wn.origin hi
    have l := u.input hi
    rcases u with rfl|rfl
    · exact fact_twist wm d s
    exact der_twist wm l d s
  all_goals decide +kernel

end ThreeFours.NinetyOne

namespace ThreeFours.NinetyOne
open Nat QDomain
local notation "D" => numDerangements
set_option maxHeartbeats 1500000
local instance unarySeven : Fact (Nat.Prime 7) := ⟨by decide⟩
variable {k m : ℕ} {x : ℚ}

theorem no_fact (hk : 0 < k) : m.factorial ≠ 91^k := by
  intro e
  have lg : 7 ≤ m := (Nat.Prime.dvd_factorial (by decide : Nat.Prime 7)).mp
    (by rw [e]; exact dvd_trans (by decide : 7 ∣ 91) (dvd_pow_self _ hk.ne'))
  have d := Nat.dvd_factorial (by decide : 0 < 2) (show 2 ≤ m by omega)
  rw [e] at d
  exact (by decide : ¬2 ∣ 91) (Nat.prime_two.dvd_of_dvd_pow d)

private theorem cubic (hm : 8 ≤ m) : 3*m^3 < m.factorial := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [factorial_succ]
    have h1 := Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 3
    have h2 := Nat.mul_le_mul_right (3*n^3) (show 8 ≤ n+1 by omega)
    have h3 := Nat.mul_lt_mul_of_pos_left ih (show 0 < n+1 by omega)
    nlinarith only [h1,h2,h3]

/-- At 7 every zero of D comes from the explicit factor m-1. -/
theorem no_der (hk : 0 < k) : D m ≠ 91^k := by
  intro e
  have v : padicValNat 7 (D m) = k := by
    rw [e,padicValNat.pow,show padicValNat 7 91 = 1 by decide +kernel,mul_one]
  have d : 7 ∣ D m := padicValNat.dvd_of_ne_zero (by omega)
  have parity : m%2 = 0 := by
    have nd : ¬2 ∣ D m := by
      rw [e]; exact fun h => (by decide : ¬2 ∣ 91) (Nat.prime_two.dvd_of_dvd_pow h)
    have := Cancel.derParity m
    omega
  have r : m%14=8 := by
    have s : ∀ i : Fin 14, 7 ∣ derMod 14 i.val → i.val=1 ∨ i.val=8 := by decide +kernel
    have a := s ⟨m%14,by omega⟩ (by
      change 7 ∣ derMod 14 (m%14)
      rw [← der_period _ _ (by decide) (by decide)]
      exact (Nat.dvd_mod_iff (by decide : 7 ∣ 14)).mpr d)
    change m%14=1 ∨ m%14=8 at a
    omega
  have bound : 7^k ≤ m := by
    obtain ⟨j,rfl⟩ : ∃ j, m=j+2 := ⟨m-2,by omega⟩
    have u : ¬7 ∣ D j + D (j+1) := by
      rw [← (Nat.dvd_mod_iff (by decide : 7 ∣ 14)),Nat.add_mod,
        der_period 14 _ (by decide) (by decide),der_period 14 _ (by decide) (by decide),
        show j%14=6 by omega,show (j+1)%14=7 by omega]
      decide +kernel
    rw [numDerangements_add_two,padicValNat.mul (by omega) (by intro h; rw [h] at u; simp at u),
      padicValNat.eq_zero_of_not_dvd u,add_zero] at v
    rw [← v]
    exact (Nat.le_of_dvd (by omega : 0 < j+1) pow_padicValNat_dvd).trans (by omega)
  have u : 91^k ≤ m^3 := by
    apply le_trans _ (Nat.pow_le_pow_left bound 3)
    rw [← pow_mul,mul_comm k,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have := cubic (show 8 ≤ m by omega)
  have := der_bounds (show 3 ≤ m by omega)
  omega

theorem integral (h : Hit 91 m) : ∃ k : ℕ, 0 < k ∧ m = 91^k := by
  obtain ⟨k,hk,e⟩ := h.positive_or_inverse
  rw [Nat.abs_cast] at e
  norm_num only [Nat.cast_ofNat] at e
  rcases e with e|e
  · exact ⟨k,hk,by exact_mod_cast e⟩
  have g : 1 < (91:ℚ)^k := one_lt_pow₀ (by norm_num) hk.ne'
  have lo : 0 < (m:ℚ) := by rw [e]; positivity
  have hi : (m:ℚ) < 1 := by rw [e]; exact inv_lt_one_of_one_lt₀ g
  have : m < 1 := by exact_mod_cast hi
  have : 0 < m := by exact_mod_cast lo
  omega

theorem no_literal {i : ℕ} (a : Literal i x) (h : Hit 91 x) : False := by
  have r : ((1/91:ℚ) < |x| ∧ |x| < 91) ∨ |x| = 444 := by
    have b : ((1/91:ℝ) < |(x:ℝ)| ∧ |(x:ℝ)| < 91) ∨ |(x:ℝ)| = 444 := by
      rcases a with ⟨_,u|u|u⟩|⟨_,u|u|u|u|u⟩|⟨_,u|u|u|u|u|u|u⟩ <;> rw [u] <;> norm_num
    rw [← Rat.cast_abs] at b
    rcases b with ⟨l,u⟩|r
    · exact .inl ⟨Rat.cast_lt (K:=ℝ) |>.mp (by push_cast; simpa using l),by exact_mod_cast u⟩
    exact .inr (by exact_mod_cast r)
  obtain ⟨k,hk,e⟩ := h.positive_or_inverse
  norm_num only [Nat.cast_ofNat] at e
  have l : (91:ℚ) ≤ 91^k := le_self_pow₀ (by norm_num) hk.ne'
  rcases e with e|e
  · rcases r with r|r
    · linarith
    by_cases v : k=1
    · rw [v,pow_one] at e; linarith
    have z := pow_le_pow_right₀ (show (1:ℚ) ≤ 91 by norm_num) (show 2 ≤ k by omega)
    linarith
  have lo : (1/91:ℚ) < |x| := by rcases r with r|r <;> linarith
  rw [e,one_div] at lo
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<91) l).not_gt (by simpa)

end ThreeFours.NinetyOne

namespace ThreeFours.NinetyOne
open QDomain
local instance axisSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
variable {x y z : ℝ} {a b c : ℚ}
set_option maxHeartbeats 1500000

theorem base (h : Hit 91 c) (ha : 0 < a) (hc : 0 ≤ c)
    (e : c^b.den = a^b.num) : Hit 91 a := by
  obtain ⟨k,hk,hc'⟩ := h
  rw [abs_of_nonneg hc] at hc'
  have eq : a^b.num = ((91:ℕ):ℚ)^(k*(b.den:ℤ)) := by
    rw [zpow_mul,← hc',zpow_natCast,e]
  have hw := congrArg (padicValRat 7) eq
  rw [padicValRat.zpow,padicValRat.zpow,show padicValRat 7 ((91:ℕ):ℚ) = 1 by decide +kernel,
      mul_one] at hw
  have nz : b.num * padicValRat 7 a ≠ 0 := by
    rw [hw]
    exact mul_ne_zero hk (by exact_mod_cast b.den_pos.ne')
  refine ⟨padicValRat 7 a,right_ne_zero_of_mul nz,?_⟩
  rw [abs_of_pos ha]
  apply (zpow_left_inj₀ ha.le (by positivity) (left_ne_zero_of_mul nz)).mp
  rw [← zpow_mul,mul_comm (padicValRat 7 a),hw,eq]

theorem nonzero (h : Axis 91 x) : x ≠ 0 ∧ Radical x := by
  obtain ⟨q,k,hk,e⟩ := h
  have ne : ((91:ℕ):ℝ)^k ≠ 1 := (one_lt_pow₀ (by norm_num) hk.ne').ne'
  have nq : q ≠ 0 := by intro z; rw [z,Rat.cast_zero,Real.rpow_zero] at e; exact ne e.symm
  constructor
  · intro z
    rw [z,abs_zero,Real.zero_rpow (by exact_mod_cast nq : (q:ℝ) ≠ 0)] at e
    exact (by positivity : ((91:ℕ):ℝ)^k ≠ 0) e.symm
  · apply Radical.of_abs
    apply Radical.of_rpow (abs_nonneg x) nq
    rw [e]
    simpa using Radical.rat ((91:ℚ)^k)

theorem rational (h : Axis 91 (a:ℝ)) : Hit 91 a := by
  have na := (nonzero h).1
  obtain ⟨q,k,hk,e⟩ := h
  have hit : Hit 91 (((91:ℕ):ℚ)^k) :=
    ⟨k,by positivity,by rw [abs_of_nonneg (by positivity),zpow_natCast]⟩
  have f : (((91:ℕ):ℚ)^k)^q.den = |a|^q.num := by
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_pow,Rat.cast_pow,Rat.cast_natCast,← e,clear_rpow (abs_nonneg _),
        Rat.cast_zpow,Rat.cast_abs]
  simpa only [Hit,abs_abs] using base hit (abs_pos.mpr (by exact_mod_cast na)) (by positivity) f

/-- Descend through the roots. At the final irrational step the square
would be 91 times a rational square, which the Jacobi test forbids. -/
theorem share (h : Axis 91 z) (w : Writes 1 (z*a)) (nz : a ≠ 0) : ∃ q : ℚ, (q:ℝ) = z := by
  obtain ⟨j,r,e⟩ := w.one_dyadic
  induction j generalizing z a with
  | zero =>
    simp only [pow_zero,pow_one] at e
    exact ⟨r/a,by rw [Rat.cast_div,e,mul_div_cancel_right₀ _ (by exact_mod_cast nz)]⟩
  | succ j ih =>
    by_contra iz
    change Irrational z at iz
    have iu : Irrational (z*a) := iz.mul_ratCast nz
    have w2 := w.one_square iu
    rw [pow_succ',pow_mul] at e
    rw [mul_pow,← Rat.cast_pow] at e w2
    obtain ⟨q,eq⟩ := ih (h.power (by decide : 0 < 2)) w2 (pow_ne_zero _ nz) e
    have ax := h.power (by decide : 0 < 2)
    rw [← eq] at ax w2
    have pq : 0 < q := by exact_mod_cast (show (0:ℝ) < q by rw [eq]; exact sq_pos_of_ne_zero iz.ne_zero)
    obtain ⟨m,_,em⟩ := rational ax
    rw [abs_of_pos pq] at em
    norm_num only [Nat.cast_ofNat] at em
    rcases Int.even_or_odd m with ⟨i,hi⟩ | ⟨i,hi⟩
    · have sq : z^2 = (((91:ℚ)^i:ℚ):ℝ)^2 := by
        rw [← eq,em,hi,zpow_add₀ (by norm_num : (91:ℚ) ≠ 0),Rat.cast_mul,sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with g|g
      · exact iz ⟨(91:ℚ)^i,g.symm⟩
      exact iz ⟨-((91:ℚ)^i),by rw [Rat.cast_neg,g]⟩
    have b : Atom (q*a^2) := by rwa [Atom,Rat.cast_mul]
    apply no_twist b (by positivity)
    refine ⟨(91:ℚ)^i*a*91,?_⟩
    rw [em,hi,zpow_add₀ (by norm_num : (91:ℚ) ≠ 0),zpow_one,mul_comm (2:ℤ),zpow_mul]
    norm_num
    ring

theorem one (w : Writes 1 x) (h : Axis 91 x) : False := by
  obtain ⟨q,rfl⟩ := share h (a:=1) (by simpa) one_ne_zero
  exact no_one w (rational h)

theorem sum (u : Writes 1 x) (v : Writes 1 y) (h : Axis 91 (x+y)) : False := by
  obtain ⟨nz,rad⟩ := nonzero h
  by_cases nx : x = 0
  · exact one v (by simpa [nx] using h)
  have add : x/(x+y)+y/(x+y) = ((1:ℚ):ℝ) := by rw [← add_div,div_self nz,Rat.cast_one]
  obtain ⟨⟨a,ha⟩,_⟩ := (u.one_radical.div rad).rational_sum
    (v.one_radical.div rad) one_ne_zero add
  have na : a ≠ 0 := by
    intro e
    rw [e,Rat.cast_zero] at ha
    exact div_ne_zero nx nz ha.symm
  obtain ⟨q,hq⟩ := share h (a:=a) (by rw [ha,mul_div_cancel₀ _ nz]; exact u) na
  obtain ⟨c,rfl⟩ : ∃ c : ℚ, (c:ℝ)=x := ⟨q*a,by rw [Rat.cast_mul,hq,ha,mul_div_cancel₀ _ nz]⟩
  obtain ⟨b,rfl⟩ : ∃ b : ℚ, (b:ℝ)=y := ⟨q-c,by rw [Rat.cast_sub,hq]; ring⟩
  exact no_sum u v (rational (by rw [Rat.cast_add]; exact h))

theorem scale (u : Writes 1 x) (v : Atom b) (f : Factor x b z) (h : Axis 91 z) : False := by
  obtain ⟨_,ny⟩ := f.nz (nonzero h).1
  have nb : b ≠ 0 := by exact_mod_cast ny
  have rat : ∃ q : ℚ, (q:ℝ) = z := by
    rcases f with f|f|f
    · exact share h (a:=b⁻¹) (by rw [f,Rat.cast_inv,mul_inv_cancel_right₀ ny]; exact u)
        (inv_ne_zero nb)
    · exact share h (a:=b) (by rw [f,div_mul_cancel₀ _ ny]; exact u) nb
    obtain ⟨q,e⟩ := share h.inv (a:=b) (by rw [f,inv_div,div_mul_cancel₀ _ ny]; exact u) nb
    exact ⟨q⁻¹,by rw [Rat.cast_inv,e,inv_inv]⟩
  obtain ⟨a,rfl⟩ := (f.rat_iff (nonzero h).1 rat).mpr ⟨b,rfl⟩
  rcases f with rfl|rfl|rfl
  · exact no_mul u v (rational (by rw [Rat.cast_mul]; exact h))
  · exact no_div u v (rational (by rw [Rat.cast_div]; exact h))
  exact no_div v u (rational (by rw [Rat.cast_div]; exact h))

theorem point (w : Pair a) (h : Axis 91 (a:ℝ)) : False := by
  have hit := rational h
  cases w with
  | lit l => exact no_literal l hit
  | fact m => obtain ⟨k,hk,e⟩ := integral hit; exact no_fact hk e
  | der m => obtain ⟨k,hk,e⟩ := integral hit; exact no_der hk e
  | sum a b => exact no_sum a b hit
  | mul a b => exact no_mul a b hit
  | div a b _ => exact no_div a b hit
  | pow a b p g e => exact no_one a (base hit p g e)

end ThreeFours.NinetyOne

namespace ThreeFours.NinetyOne
open QDomain
variable {x y z : ℝ} {k : ℕ}

theorem faceSector (h : Face z) : Sector 91 z := by
  cases h with
  | @point z q u e =>
    have a : Radical z := Radical.of_abs (by rw [e,← Rat.cast_abs]; exact Radical.rat _)
    exact Sector.plain a.algebraic (fun w => point u (by simpa only [Axis,e] using w))
  | sum u v => exact Sector.plain (u.one_algebraic.add v.one_algebraic) (sum u v)
  | scale u v f =>
    apply Sector.plain _ (scale u v f)
    have a := u.one_radical
    have b := v.real.one_radical
    rcases f with rfl|rfl|rfl
    · exact (a.mul b).algebraic
    · exact (a.div b).algebraic
    exact (b.div a).algebraic
  | power u p _ v e =>
    exact ⟨_,_,p.le,one u.real,u.real.one_algebraic,v.one_algebraic,e⟩

theorem sector (w : A₂ x) : Sector 91 x := by
  obtain ⟨j,f⟩ := w
  obtain ⟨b,c,p,h,a,g,e⟩ := faceSector f
  let d := (2^j:ℕ)
  have dp : 0 < d := by unfold d; positivity
  have nd : (d:ℝ) ≠ 0 := by positivity
  refine ⟨b,c*(d:ℝ)⁻¹,p,h,a,g.mul (isAlgebraic_natCast _).inv,?_⟩
  apply (pow_left_inj₀ (abs_nonneg _) (Real.rpow_nonneg p _) dp.ne').mp
  rw [← Real.rpow_mul_natCast p,mul_assoc,inv_mul_cancel₀ nd,mul_one,← e,abs_pow]

private theorem avoid (sc : Schanuel) (hk : 0 < k) (wx : Sector 91 x)
    (wy : Sector 91 y ∨ IsAlgebraic ℚ y) : |x|^y ≠ ((91:ℕ):ℝ)^k := by
  intro e
  obtain ⟨a,c,pa,off,aa,ac,f⟩ := wx
  rw [f,← Real.rpow_mul pa] at e
  have nz : a^(c*y) ≠ 0 := by rw [e]; positivity
  have no : a^(c*y) ≠ 1 := by rw [e]; exact (one_lt_pow₀ (by norm_num) hk.ne').ne'
  have pos : 0 < a := by
    rcases pa.eq_or_lt with rfl|p
    · by_cases z : c*y = 0
      · exact (no (by rw [z,Real.rpow_zero])).elim
      exact (nz (Real.zero_rpow z)).elim
    exact p
  have ne : a ≠ 1 := by rintro rfl; exact no (Real.one_rpow _)
  have alg : IsAlgebraic ℚ (a^(c*y)) := by rw [e]; exact (isAlgebraic_natCast _).pow _
  have g : ∃ q : ℚ, (q:ℝ) = c*y := by
    rcases wy with v|v
    · exact v.exponent sc pos ne aa ac alg
    by_contra irr
    exact sc.transcendental_rpow pos ne aa (ac.mul v) irr alg
  obtain ⟨q,r⟩ := g
  exact off ⟨q,k,hk,by rw [abs_of_nonneg pa,r,e]⟩

theorem off_axis (sc : Schanuel) (w : A₂ x) : ¬Axis 91 x := by
  rintro ⟨q,k,hk,e⟩
  exact avoid sc hk (sector w) (.inr (Radical.rat q).algebraic) e

theorem two : ¬ Writes 2 (91:ℝ) := by
  intro w
  exact off_axis OAI.NumberTheory.Transcendence.schanuel (w.surface rfl)
    ⟨1,1,by decide,by norm_num⟩

/-- Neither orientation of the last power can work, at any root depth. -/
theorem powers (sc : Schanuel) (wx : Writes 1 x) (wy : A₂ y) (hk : 0 < k) :
    |x|^y ≠ ((91:ℕ):ℝ)^k ∧ |y|^x ≠ ((91:ℕ):ℝ)^k := by
  have sx := Sector.plain wx.one_algebraic (one wx)
  exact ⟨avoid sc hk sx (.inl (sector wy)),avoid sc hk (sector wy) (.inr wx.one_algebraic)⟩

def Remaining : Prop :=
  ∃ (j : ℕ) (x y : ℝ), Writes 1 x ∧ Writes 2 y ∧ Arithmetic x y ((91:ℝ)^(2^j:ℕ))

private theorem reorder {i j : ℕ} (sc : Schanuel) (hx : Writes i x) (hy : Writes j y)
    (h : i+j=3) (top : Last x y ((91:ℝ)^(2^k:ℕ))) : Remaining := by
  have := hx.positive
  have := hy.positive
  have finish {x y : ℝ} (u : Writes 1 x) (v : Writes 2 y) (e : Last x y ((91:ℝ)^(2^k:ℕ))) :
      Remaining := by
    have g := powers sc u (v.surface rfl) (by positivity : 0 < 2^k)
    norm_num only [Nat.cast_ofNat] at g
    exact ⟨k,x,y,u,v,e.resolve_right (not_or.mpr g)⟩
  rcases show (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact finish hx hy top
  apply finish hy hx
  unfold Last Arithmetic at *
  rw [add_comm y x,abs_sub_comm y x,mul_comm y x]
  tauto

private theorem reduce {i : ℕ} (sc : Schanuel) (w : Writes i z) :
    i = 3 → ∀ k : ℕ, |z| = (91:ℝ)^(2^k:ℕ) → Remaining := by
  induction w with
  | lit h =>
    intro he k e
    have hit (a : ℚ) (u : Literal 3 a) (v : |(a:ℝ)| = (91:ℝ)^(2^k:ℕ)) : Remaining := by
      exact (no_literal u (rational (by
        exact ⟨1,2^k,by positivity,by rw [Rat.cast_one,Real.rpow_one,v]; norm_num⟩))).elim
    rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩
    · omega
    · omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hit 444 (by norm_num [Literal]) (by push_cast; exact e)
    · exact hit (222/5) (by norm_num [Literal]) (by push_cast; exact e)
    · exact hit (111/25) (by norm_num [Literal]) (by push_cast; exact e)
    · exact hit (111/250) (by norm_num [Literal]) (by push_cast; exact e)
    · exact hit (400/9) (by norm_num [Literal]) (by push_cast; exact e)
    · exact hit (40/9) (by norm_num [Literal]) (by push_cast; exact e)
    · exact hit (4/9) (by norm_num [Literal]) (by push_cast; exact e)
  | neg _ ih =>
    intro he k e
    exact ih he k (by simpa using e)
  | sqrt _ hx ih =>
    intro he k e
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at e
    exact ih he (k+1) (by rw [pow_succ (2:ℕ),pow_mul,← e,Real.sq_sqrt hx,abs_of_nonneg hx])
  | fact =>
    intro _ k e
    rw [Nat.abs_cast] at e
    exact (no_fact (by positivity : 0 < 2^k) (by exact_mod_cast e)).elim
  | der =>
    intro _ k e
    rw [Nat.abs_cast] at e
    exact (no_der (by positivity : 0 < 2^k) (by exact_mod_cast e)).elim
  | add hx hy _ _ =>
    intro he k e
    exact reorder sc hx hy he (.inl (.inl e))
  | sub hx hy _ _ =>
    intro he k e
    exact reorder sc hx hy he (.inl (.inr (.inl e)))
  | mul hx hy _ _ =>
    intro he k e
    exact reorder sc hx hy he (.inl (.inr (.inr (.inl e))))
  | div hx hy ne _ _ =>
    intro he k e
    exact reorder sc hx hy he (.inl (.inr (.inr (.inr (.inl ⟨ne,e⟩)))))
  | pow hx hy _ _ _ =>
    intro he k e
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at e
    exact reorder sc hx hy he (.inr (.inl e))

theorem reduction (w : Writes 3 (91:ℝ)) : Remaining :=
  reduce OAI.NumberTheory.Transcendence.schanuel w rfl 0 (by norm_num)

end ThreeFours.NinetyOne

namespace ThreeFours.NinetyOne
open QDomain QDomain.Checks QDomain.Depth
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
private def qps := [2,169,31,11]
private def qc : Chart := ⟨qps,eval% edges qps,[],
    eval% frac qps 2 5,eval% frac qps 4 9,eval% frac qps 2 3⟩
private theorem qcl : qc.Closed := by decide +kernel
private abbrev F := ZMod qc.M
private def qt : List ℕ := eval% close (fun x => x*x%qc.M) 6 [91]
private theorem qloop : 91 ∈ qt ∧ ∀ t ∈ qt, t*t%qc.M ∈ qt := by decide +kernel

/-- Two states at indices 6 and 18 agree, and no earlier positive state
has both entries in the projection of the one-digit set. -/
private theorem test : ∀ t ∈ qt, ∀ a ∈ qc.mag,
    quad (t:F) a 18 = quad (t:F) a 6 ∧
    ∀ j : Fin 18, (quad (t:F) a (j.val+1)).1.val ∈ qc.mag →
      (quad (t:F) a (j.val+1)).2.val ∉ qc.mag := by
  decide +kernel

private theorem all_steps {t a : ℕ} (ht : t ∈ qt) (ha : a ∈ qc.mag) {j : ℕ} (hj : 0 < j) :
    (quad (t:F) a j).1.val ∈ qc.mag → (quad (t:F) a j).2.val ∉ qc.mag := by
  obtain ⟨p,h⟩ := test t ht a ha
  have rep (n : ℕ) : quad (t:F) a (18+n) = quad (t:F) a (6+n) := by
    induction n with
    | zero => exact p
    | succ n ih => rw [← Nat.add_assoc,← Nat.add_assoc,quad,quad,ih]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j ≤ 18
    · simpa only [Nat.sub_add_cancel hj] using h ⟨j-1,by omega⟩
    obtain ⟨n,rfl⟩ : ∃ n, j = 18+n := ⟨j-18,by omega⟩
    rw [rep]; exact ih _ (by omega) (by omega)

private theorem qhere (k : ℕ) : ∃ t ∈ qt, ((91:ℕ)^(2^k:ℕ) : F) = t := by
  induction k with
  | zero => exact ⟨91,qloop.1,by norm_num⟩
  | succ k ih =>
    obtain ⟨t,mt,e⟩ := ih
    exact ⟨_,qloop.2 t mt,by rw [pow_succ (2:ℕ),pow_mul,e,ZMod.natCast_mod,Nat.cast_mul,sq]⟩

private def RealRep (x : ℝ) (r : F) : Prop := ∃ q : ℚ, (q:ℝ) = x ∧ Rep q r

private theorem RealRep.add {x y : ℝ} {a b : F} (h : RealRep x a) (g : RealRep y b) :
    RealRep (x+y) (a+b) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := g
  exact ⟨p+q,Rat.cast_add _ _,hp.add hq⟩

private theorem RealRep.mul {x y : ℝ} {a b : F} (h : RealRep x a) (g : RealRep y b) :
    RealRep (x*y) (a*b) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := g
  exact ⟨p*q,Rat.cast_mul _ _,hp.mul hq⟩

private theorem RealRep.square {x : ℝ} {a : F} (h : RealRep x a) : RealRep (x^2) (a^2) := by
  simpa only [sq] using h.mul h

private theorem RealRep.image {x : ℝ} {a : F} (h : RealRep x a)
    (w : Writes 1 x) (p : 0 ≤ x) : a.val ∈ qc.mag := by
  obtain ⟨q,rfl,g⟩ := h
  obtain ⟨i,hi,ri⟩ := qcl.digit (x:=q) w
  rw [abs_of_nonneg (by exact_mod_cast p : 0 ≤ q)] at ri
  have sm : ∀ i ∈ qc.mag, i < qc.M := by decide +kernel
  rw [g.unique ri,ZMod.val_natCast,Nat.mod_eq_of_lt (sm _ hi)]
  exact hi

private theorem RealRep.trace {x y : ℝ} {a b : F} (h : RealRep x a) (g : RealRep y b)
    (j : ℕ) :
    RealRep (quad x y j).1 (quad a b j).1 ∧ RealRep (quad x y j).2 (quad a b j).2 := by
  induction j with
  | zero => exact ⟨h,g⟩
  | succ j ih =>
    have four : RealRep 4 4 := ⟨4,by norm_num,by simpa using Rep.nat 4⟩
    exact ⟨ih.1.square.add ih.2,(four.mul ih.1.square).mul ih.2⟩
theorem no_irrational_sum {T k j : ℕ} {x u v : ℝ}
    (et : T = 91^(2^k:ℕ))
    (hx : Writes 1 x) (hi : Irrational x) (hu : Writes 1 u) (hv : Writes 1 v)
    (e : ((T:ℝ)+x)^(2^j : ℕ) = u+v) : False := by
  have ht : 0 < T := by rw [et]; positivity
  have h := hx.one_dyadic
  obtain ⟨a,b,_,hb,he⟩ := h.split_sum hi ht hu.one_radical hv.one_radical e (by positivity)
  have both : Writes 1 (a:ℝ) ∧ Writes 1 ((b:ℝ)*x) ∧
      ((T:ℝ)+x)^(2^j : ℕ) = (a:ℝ)+b*x := by
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hu,hv,e⟩
    · exact ⟨hv,hu,e.trans (add_comm _ _)⟩
  obtain ⟨wa,wb,eq⟩ := both
  by_cases j0 : j = 0
  · have ee : ((T:ℚ):ℝ)+((1:ℚ):ℝ)*x = (a:ℝ)+b*x := by simpa [j0] using eq
    have ea := DyadicRoot.const_unique hi ee
    rw [← ea] at wa
    apply one wa
    exact ⟨1,2^k,by positivity,by rw [Rat.cast_one,Real.rpow_one,Rat.cast_natCast,Nat.abs_cast,et,Nat.cast_pow]⟩
  have hj : 0 < j := Nat.pos_of_ne_zero j0
  have hs : 2 ≤ 2^j := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  obtain ⟨A,hA⟩ := h.square_rational hi ht hu.one_radical hv.one_radical e hs
  obtain ⟨p,q,hp,ep,eq'⟩ := quad_coords hA T j
  have eap := DyadicRoot.const_unique hi (eq.symm.trans hp)
  subst p
  have ebq := add_left_cancel (eq.symm.trans hp)
  obtain ⟨t,mt,rt⟩ := qhere k
  have tr : RealRep T (t:F) := by
    refine ⟨T,by simp,?_⟩
    have ht' : (T:F) = t := by rw [et,Nat.cast_pow]; exact rt
    rw [← ht']
    exact Rep.nat _
  obtain ⟨i,mi,ri⟩ := qcl.digit (x:=A) (by rw [Atom,hA]; exact hx.one_square hi)
  have nonneg : 0 ≤ A := by exact_mod_cast (show 0 ≤ (A:ℝ) by rw [hA]; positivity)
  rw [abs_of_nonneg nonneg] at ri
  have ar : RealRep (x^2) (i:F) := ⟨A,hA,ri⟩
  obtain ⟨left,right⟩ := tr.trace ar j
  obtain ⟨l,r⟩ := quad_nonneg T x j
  exact all_steps mt mi hj (left.image (by rw [ep]; exact wa) l)
    (right.image (by rw [eq',← ebq]; exact wb.one_square (hi.ratCast_mul hb)) r)

variable {x y : ℝ} {k : ℕ}

theorem translate (sc : Schanuel) (hx : Writes 1 x) (hy : A₂ y)
    (e : x+y = (91:ℝ)^(2^k:ℕ)) : ∃ a b : ℚ, (a:ℝ) = x ∧ (b:ℝ) = y := by
  let T := 91 ^ (2^k:ℕ)
  have he : x+y = (T:ℝ) := by simpa [T] using e
  have pos : 0 < T := by unfold T; positivity
  have rx : ∃ q : ℚ, (q:ℝ) = x := by
    by_contra ix
    change Irrational x at ix
    obtain ⟨j,f⟩ := hy
    have av : IsAlgebraic ℚ y := by
      rw [show y = (T:ℝ)-x by linarith]
      exact (isAlgebraic_natCast _).sub hx.one_algebraic
    rcases f.radical_or_sum sc (av.pow _) with r|⟨a,b,u,v,g⟩
    · exact ix (hx.one_radical.rational_sum (Radical.of_pow (by positivity) r)
        (r:=T) (by positivity) (by simpa using he)).1
    exact no_irrational_sum (k:=k) (T:=T) rfl hx.neg ix.neg u v
      (by rw [show (T:ℝ) + -x = y by linarith]; exact g)
  obtain ⟨a,rfl⟩ := rx
  exact ⟨a,T-a,rfl,by push_cast; linarith⟩

end ThreeFours.NinetyOne


namespace ThreeFours.NinetyOne
open QDomain
variable {x y : ℝ} {a b : ℚ} {n k : ℕ}

theorem shift (sc : Schanuel) (hx : Writes 1 x) (hy : A₂ y)
    (e : |x+y| = (91:ℝ)^(2^k:ℕ)) : Cut 91 := by
  have aux {x y : ℝ} (a : Writes 1 x) (b : A₂ y) (d : x+y = (91:ℝ)^(2^k:ℕ)) : Cut 91 := by
    obtain ⟨p,q,rfl,rfl⟩ := translate sc a b d
    refine ⟨p,q,a,b.shadow sc,.inl ⟨k,?_⟩⟩
    rw [show p+q=(91:ℚ)^(2^k:ℕ) by exact_mod_cast d,abs_of_nonneg (by positivity)]
    norm_num
  rcases abs_choice (x+y) with f|f <;> rw [f] at e
  · exact aux hx hy e
  rw [neg_add] at e
  exact aux hx.neg hy.neg e

theorem project (sc : Schanuel) (a : Writes 1 x) (b : A₂ y)
    (f : Arithmetic x y ((91:ℝ)^(2^k:ℕ))) : RationalCases 91 := by
  have c := A₂.dilate (n:=91) (k:=k) sc (by decide) a.abs b.abs
  norm_num only [Nat.cast_ofNat] at c
  rcases f with f|f|f|⟨_,f⟩|⟨_,f⟩
  · exact .inl (shift sc a b f)
  · rw [sub_eq_add_neg] at f
    exact .inl (shift sc a b.neg f)
  · rw [abs_mul] at f; exact c (.inl f.symm)
  · rw [abs_div] at f; exact c (.inr (.inl f.symm))
  rw [abs_div] at f; exact c (.inr (.inr f.symm))

open Cancel

/-- Two remaining kinds of rational equations. The second keeps the
effect of a common radical in three irrational one-digit inputs. -/
theorem rational_obstruction (w : Writes 3 (91:ℝ)) :
    Cut 91 ∨ ∃ (k h i j m : ℕ) (X Y q Q Z : ℚ), Entry i X ∧ Entry j Y ∧ Entry m Z ∧
      SumData X Y q Q h ∧ Relation ((91:ℚ)^(2^k*h)) Q Z := by
  obtain ⟨k,_,_,a,b,f⟩ := reduction w
  rcases project OAI.NumberTheory.Transcendence.schanuel a (b.surface rfl) f with
    cut|⟨l,_,_,u,irr,v,e⟩
  · exact .inl cut
  refine .inr ⟨l,?_⟩
  simpa only [Nat.cast_ofNat] using to_entries (by decide : 0 < 91) u irr v e

end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.no_twist
#print axioms ThreeFours.NinetyOne.two
#print axioms ThreeFours.NinetyOne.off_axis
#print axioms ThreeFours.NinetyOne.powers
#print axioms ThreeFours.NinetyOne.reduction
#print axioms ThreeFours.NinetyOne.translate
#print axioms ThreeFours.NinetyOne.rational_obstruction
