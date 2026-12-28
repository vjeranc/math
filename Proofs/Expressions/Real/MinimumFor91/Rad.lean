import Proofs.Expressions.Real.MinimumFor91.Scale

/-! Locally the common radical gives a projective triple. At any good
prime either the parameter is integral or its inverse vanishes. -/

namespace ThreeFours.NinetyOne.Rad
open Nat QDomain QDomain.Checks QDomain.Depth Cancel Residues
set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
variable {X Y q Q Z : ℚ} {h p : ℕ}

/-- Local residue tests use the projective coordinates of the sum.
They never need the order on the original rational operands. -/
structure Coordinates (X Y q Q : ℚ) (h : ℕ) : Prop where
  dyadic : ∃ j : ℕ, h = 2^(j+1)
  ratio : X * q^h = Y
  total : X * (1+q)^h = Q

theorem coordinates (s : SumData X Y q Q h) : Coordinates X Y q Q h :=
  ⟨s.dyadic, s.ratio, s.total⟩

/-- Exchanging the operands changes the chart parameter to its reciprocal. -/
theorem Coordinates.swap (s : Coordinates X Y q Q h) (nq : q ≠ 0) :
    Coordinates Y X q⁻¹ Q h := by
  refine ⟨s.dyadic,?_,?_⟩
  · rw [← s.ratio,inv_pow,mul_inv_cancel_right₀ (pow_ne_zero _ nq)]
  · rw [← s.total,← s.ratio,mul_assoc,← mul_pow,mul_add,mul_one,mul_inv_cancel₀ nq,add_comm]

theorem local_chart [Fact p.Prime] {x y : ZMod p} (s : Coordinates X Y q Q h)
    (hx : Rep X x) (hy : Rep Y y) :
    (x = 0 ∧ Rep Q y) ∨ ∃ a : ZMod p, y = x*a^h ∧ Rep Q (x*(1+a)^h) := by
  have one : Rep 1 (1:ZMod p) := by simpa using (Rep.nat (M:=p) 1)
  by_cases d : (q.den : ZMod p) = 0
  · have nz : (q.num : ZMod p) ≠ 0 := by
      obtain ⟨a,b,e⟩ := q.isCoprime_num_den
      have z := congrArg (Int.castRingHom (ZMod p)) e
      simp only [map_add,map_mul,map_one,Int.coe_castRingHom,Int.cast_natCast,d] at z
      intro f
      simp [f] at z
    have rq : Rep q⁻¹ (0:ZMod p) := by
      refine ⟨q.den,q.num,fun z => nz (by rw [z,Int.cast_zero]),isUnit_iff_ne_zero.mpr nz,?_,?_⟩
      · push_cast
        rw [← Rat.mul_den_eq_num,inv_mul_cancel_left₀]
        intro z; simp [z] at nz
      · simp [d]
    have nq : q ≠ 0 := fun z => nz (by simp [z])
    have inv := s.swap nq
    have pos : 0 < h := by obtain ⟨j,rfl⟩ := s.dyadic; positivity
    left
    constructor
    · rw [← inv.ratio] at hx
      simpa [zero_pow pos.ne'] using hx.unique (hy.mul (rq.pow h))
    · rw [← inv.total]
      simpa using hy.mul ((one.add rq).pow h)
  let a := (q.num : ZMod p)/(q.den : ZMod p)
  have rq : Rep q a := by
    refine ⟨q.num,q.den,by exact_mod_cast q.den_ne_zero,?_,?_,?_⟩
    · rw [Int.cast_natCast]; exact isUnit_iff_ne_zero.mpr d
    · rw [Int.cast_natCast,Rat.mul_den_eq_num]
    · rw [Int.cast_natCast]; exact (div_mul_cancel₀ _ d).symm
  right
  refine ⟨a,?_,?_⟩
  · rw [← s.ratio] at hy
    exact hy.unique (hx.mul (rq.pow _))
  · rw [← s.total]; exact hx.mul ((one.add rq).pow _)

def primes : List ℕ := [31,43,127,131,23,73,79,101]
def ps := 2 :: primes
def c : Chart := ⟨ps,eval% edges ps,eval% targets91 ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : Valid c := by decide +kernel
abbrev M := c.M
abbrev V := ZMod M
abbrev mag := c.mag
def zs := eval% c.mag.filter (fun z => z%31 != 0)
def ts := eval% close (fun x => x*x%M) 128 [91*91]
def ti : List ℕ := eval% ts.map (fun z => Depth.frac ps 1 z)
def zi : List ℕ := eval% (zs.filter (fun z => z.gcd primes.prod == 1)).map fun z => Depth.frac primes 1 z

theorem prime : ∀ p ∈ primes, p.Prime ∧ p ∣ M ∧ (91:ZMod p) ≠ 0 := by decide +kernel

theorem digit (w : Digit X) : ∃ t ∈ mag, Rep X (t:V) := by
  simpa only [abs_of_nonneg w.1.le] using ok.1.digit w.2

theorem low (w : Digit Z) (l : QDomain.p Z ≤ 0) : ∃ z ∈ zs, Rep Z (z:V) := by
  have included : ∀ t ∈ mag, t%31 ≠ 0 → t ∈ zs := by decide +kernel
  obtain ⟨z,m,hz⟩ := digit w
  refine ⟨z,included _ m ?_,hz⟩
  intro f
  have g := hz.project (by decide : 31 ∣ M)
  rw [(ZMod.natCast_eq_zero_iff z 31).mpr (Nat.dvd_of_mod_eq_zero f)] at g
  exact l.not_gt (Growth.high ⟨w.1.le,w.2⟩ w.1 g)

theorem target (k : ℕ) : ∃ t ∈ ts, Rep (T (k+1)) (t:V) := by
  have a : 91*91 ∈ ts ∧ ∀ t ∈ ts, t*t%M ∈ ts := by decide +kernel
  induction k with
  | zero =>
    exact ⟨_,a.1,by norm_num [T]; simpa using Rep.nat (M:=M) (91*91)⟩
  | succ k ih =>
    obtain ⟨t,mt,ht⟩ := ih
    refine ⟨_,a.2 _ mt,?_⟩
    rw [← Tpow,show 2^(1:ℕ) = (2:ℕ) by decide,sq,ZMod.natCast_mod,Nat.cast_mul]
    exact ht.mul ht

def comb (ts zs : List ℕ) := ts.flatMap fun t => zs.map (fun z => t*z)
def candidates := comb (ts++ti) zs ++ comb ts zi
def Compatible (Q : ℚ) (u : ℕ) := ∀ p ∈ primes, Rep Q (u : ZMod p)

theorem invs : ∀ z ∈ zs, (∃ p ∈ primes, (z:ZMod p) = 0) ∨
    (∃ i ∈ zi, ∀ p ∈ primes, (z:ZMod p)*i=1) := by decide +kernel
theorem ti_ok : ∀ t ∈ ts, ∃ i ∈ ti, ∀ p ∈ primes, (t:ZMod p)*i=1 := by decide +kernel

theorem points (w : Digit Z) (l : QDomain.p Z ≤ 0) (wx : Digit X) (wy : Digit Y)
    (s : SumData X Y q Q h) {k : ℕ} (f : Relation (T (k+1)) Q Z) :
    ∃ u ∈ candidates, Compatible Q u := by
  obtain ⟨x,_,hx⟩ := digit wx
  obtain ⟨y,_,hy⟩ := digit wy
  obtain ⟨z,mz,hz⟩ := low w l
  obtain ⟨t,mt,ht⟩ := target k
  obtain ⟨i,mi,it⟩ := ti_ok t mt
  have rep (p : ℕ) (hp : p ∈ primes) : ∃ r : ZMod p, Rep Q r := by
    obtain ⟨pr,d,_⟩ := prime _ hp
    let : Fact p.Prime := ⟨pr⟩
    rcases local_chart (coordinates s) (hx.project d) (hy.project d) with ⟨_,e⟩|⟨a,_,e⟩
    all_goals exact ⟨_,e⟩
  have mem {a b : ℕ} {u v : List ℕ} (ma : a ∈ u) (mb : b ∈ v) : a*b ∈ comb u v :=
    List.mem_flatMap.mpr ⟨a,ma,List.mem_map.mpr ⟨b,mb,rfl⟩⟩
  rcases f with f|f|f
  · rw [f] at ht
    rcases invs _ mz with ⟨p,hp,e⟩|⟨j,mj,eq⟩
    · obtain ⟨r,rr⟩ := rep _ hp
      have d := (prime _ hp).2.1
      have u := it _ hp
      rw [(ht.project d).unique (rr.mul (hz.project d)),e,mul_zero,zero_mul] at u
      let : Fact p.Prime := ⟨(prime _ hp).1⟩
      exact (zero_ne_one u).elim
    refine ⟨_,List.mem_append_right _ (mem mt mj),?_⟩
    intro p hp
    obtain ⟨r,rr⟩ := rep _ hp
    have d := (prime _ hp).2.1
    rw [Nat.cast_mul,(ht.project d).unique (rr.mul (hz.project d)),mul_assoc,eq _ hp,mul_one]
    exact rr
  · refine ⟨_,List.mem_append_left _ (mem (List.mem_append_left ti mt) mz),?_⟩
    intro p hp
    have d := (prime _ hp).2.1
    rw [f,Nat.cast_mul]
    exact (ht.project d).mul (hz.project d)
  · refine ⟨_,List.mem_append_left _ (mem (List.mem_append_right ts mi) mz),?_⟩
    intro p hp
    obtain ⟨r,rr⟩ := rep _ hp
    have d := (prime _ hp).2.1
    rw [f] at hz
    rw [Nat.cast_mul,(hz.project d).unique ((ht.project d).mul rr),← mul_assoc,mul_comm (i:ZMod p),
      it _ hp,one_mul]
    exact rr

end ThreeFours.NinetyOne.Rad
