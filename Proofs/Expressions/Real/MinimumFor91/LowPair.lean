import Proofs.Expressions.Real.MinimumFor91.Chord
import Proofs.Expressions.Real.MinimumFor91.Tails

namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel Checks Tails
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 73) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {X Y R Z : ℚ} {n m a i j d k : ℕ}

theorem vpPath (x : Ray Z a i) (q : ℕ) [Fact q.Prime] (hq : 0 < q) (l : q ≤ 265) :
    0 < padicValRat q Z := by
  rw [x.eq,padicValRat.of_nat]
  have z := (path_big x.base.2 i).1
  have dv := (Nat.dvd_factorial hq (l.trans x.base.2)).trans (path_dvd x.base.2 i)
  have := (dvd_iff_padicValNat_ne_zero (show path a i ≠ 0 by omega)).mp dv
  omega

structure Close (R : ℚ) (j : ℕ) : Prop where
  two : 98*(↑(2^j:ℕ):ℤ) ≤ padicValRat 2 R
  gap : 70*(↑(2^j:ℕ):ℤ) ≤ G R
  eleven : 0 < padicValRat 11 R
  marked : 0 < padicValRat 73 R

theorem close (x : Ray Z a i) (z : Digit Z) (h : Linked R (Z^d)) (hr : 0 < R)
    (hd : 0 < d) (hu : 198*(2^j:ℕ) ≤ a) : Close R j := by
  have hn := pow_pos z.1 d
  have e := h.two hr hn
  have f := h.eleven hr hn
  have g : padicValRat 73 R = padicValRat 73 (Z^d) := h.zero hr hn (by decide +kernel)
  rw [padicValRat.pow] at e f g
  have t := vpPath x 11 (by decide) (by decide)
  have r := vpPath x 73 (by decide) (by decide)
  refine ⟨?_,?_,by rw [f]; positivity,by rw [g]; positivity⟩
  · have := v_bounds 2 a (by decide)
    have v := x.values.2.2.2.2.1
    rw [e]
    exact le_trans (by omega) (le_mul_of_one_le_left (by omega) (by omega))
  rw [G,e,f,← mul_sub]
  have := v_bounds 2 a (by decide)
  have := v_bounds 11 a (by decide)
  have v := x.values.2.2.2.2
  exact le_trans (by omega) (le_mul_of_one_le_left (by omega) (by omega))

theorem lowN (g : p (n:ℚ) = 0) : ¬199 ∣ n ∨ n=0 := by
  by_cases nz : n=0
  · exact .inr nz
  unfold p at g
  rw [padicValRat.of_nat] at g
  exact .inl (fun d => (dvd_iff_padicValNat_ne_zero nz).mp d (by omega))

def tiny : List ℚ := [2,4,6,2/5,4/9,2/3]
def code (x : ℚ) := (x.num : ZMod 73)/(x.den : ZMod 73)
theorem codes : (∀ x ∈ tiny, 0 < padicValRat 2 x ∧ padicValRat 2 x ≤ 2 ∧
      0 ≤ padicValRat 11 x ∧ (x.den:ZMod 73) ≠ 0) ∧
    ∀ x ∈ tiny, ∀ y ∈ tiny, code x = code y → x=y := by decide +kernel

theorem rep_code (h : X ∈ tiny) : Rep X (code X) := by
  have a := (codes.1 _ h).2.2.2
  exact ⟨X.num,X.den,by exact_mod_cast X.den_ne_zero,by
    rw [Int.cast_natCast]; exact isUnit_iff_ne_zero.mpr a,
    by rw [Int.cast_natCast,Rat.mul_den_eq_num],
    by rw [Int.cast_natCast,code,div_mul_cancel₀ _ a]⟩

theorem split_low (x : Digit X) (h : p X = 0) :
    X ∈ tiny ∨ (∃ n : ℕ, X=n ∧ Writes 1 n ∧ ¬2 ∣ n) ∨
    (∃ n : ℕ, X=n ∧ Track n ∧ 8 ∣ n ∧ 0 < n) := by
  have s := magnitude x.2
  rw [abs_of_pos x.1] at s
  rcases s with ⟨n,w,rfl⟩|rfl|rfl|rfl
  · have nz : 0 < n := by exact_mod_cast x.1
    by_cases e : 2 ∣ n
    · by_cases b : 8 ≤ n
      · have d : 8 ∣ n := by have := w.oneShape.natural.mod8 b; omega
        exact .inr (.inr ⟨n,rfl,Tails.reach w ((lowN h).resolve_right nz.ne') e b,d,nz⟩)
      left
      obtain rfl|rfl|rfl : n=2 ∨ n=4 ∨ n=6 := by omega
      all_goals decide +kernel
    exact .inr (.inl ⟨_,rfl,w,e⟩)
  all_goals left; decide +kernel

theorem level2 (x : Digit X) (h : p X=0) :
    0 ≤ padicValRat 2 X ∧ G X ≤ 22 := by
  unfold G
  rcases split_low x h with a|⟨n,rfl,w,o⟩|⟨n,rfl,t,_,_⟩
  · have := codes.1 _ a; omega
  · rw [padicValRat.of_nat,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd o]
    omega
  rw [padicValRat.of_nat,padicValRat.of_nat]
  have := t.bound
  omega

theorem high2 {n : ℕ} (e : 8 ∣ n) (nz : 0 < n) : 3 ≤ padicValRat 2 (n:ℚ) := by
  rw [padicValRat.of_nat]
  exact_mod_cast (padicValNat_dvd_iff_le (p:=2) (n:=3) nz.ne').mp e

theorem Chord.odd (c : Chord X Y R j) (h : Close R j) (u : p X=0) (v : p Y=0) :
    padicValRat 2 X=0 ∧ padicValRat 2 Y=0 ∧
    98 + (j:ℤ) ≤ padicValRat 2 (X-Y) := by
  have a := level2 c.x u
  have b := level2 c.y v
  have eq : padicValRat 2 X = padicValRat 2 Y := by
    by_contra f
    have := (c.formula 2).2 f
    have := (c.formula 11).1
    have g := h.gap
    have : 0 < (↑(2^j:ℕ):ℤ) := by positivity
    unfold G at *
    omega
  have z : padicValRat 2 X=0 := by
    by_contra ne
    rcases split_low c.x u with r|⟨n,rfl,_,o⟩|⟨n,rfl,tn,en,nn⟩
    · have r0 := (codes.1 _ r).2.1
      rcases split_low c.y v with s|⟨m,rfl,_,o⟩|⟨m,rfl,_,em,nm⟩
      · exact c.lt.ne' (codes.2 _ r _ s (c.same h.marked _ _ (rep_code r) (rep_code s)))
      · rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd o] at eq; omega
      have := high2 em nm; omega
    · rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd o] at ne; omega
    have := high2 en nn
    rcases split_low c.y v with s|⟨m,rfl,_,o⟩|⟨m,rfl,tm,em,nm⟩
    · have := (codes.1 _ s).2.1; omega
    · rw [padicValRat.of_nat (n:=m),padicValNat.eq_zero_of_not_dvd o] at eq; omega
    have r := c.same h.marked _ _ (Rep.nat n) (Rep.nat m)
    rw [padicValRat.of_nat,padicValRat.of_nat] at eq
    have f := Tails.unique tn tm (by omega) (.inl ((ZMod.natCast_eq_natCast_iff _ _ 73).mp r))
    exact c.lt.ne' (by rw [f])
  refine ⟨z,eq.symm.trans z,?_⟩
  have hd : 0 < (↑(2^j:ℕ):ℤ) := by positivity
  have := h.two
  have l := (c.lift 2 z (by omega)).2 (by decide +kernel)
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,mul_comm _ (98:ℤ)]
  omega

end ThreeFours.NinetyOne.Geo
