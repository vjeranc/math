import Math.Shared.FiniteChecks
import Math.ThreeFours.Family

set_option autoImplicit false

/-! ## Residue certificates and divisibility of ratios -/

/-! Arithmetic shared by the remaining finite checks. The modulus can be
composite. The two integers in Rep need not be relatively prime. -/
namespace ThreeFours.QDomain.Checks
open Nat
variable {M : ℕ}

def Rep (x : ℚ) (a : (ZMod M)) : Prop :=
  ∃ u v : ℤ, v ≠ 0 ∧ IsUnit (v:(ZMod M)) ∧ x*(v:ℚ) = u ∧ (u:(ZMod M)) = a*(v:(ZMod M))

variable {a b : (ZMod M)} {x y : ℚ}

theorem Rep.nat (n : ℕ) : Rep n (n : (ZMod M)) :=
  ⟨n,1,by decide,by simp,by simp,by simp⟩

theorem Rep.fraction (m n : ℕ) (hn : n ≠ 0) (cp : n.Coprime M) (h : (m:(ZMod M)) = a*n) :
    Rep ((m:ℚ)/n) a := by
  refine ⟨m,n,by exact_mod_cast hn,?_,?_,?_⟩
  · rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime _ _).mpr cp
  · push_cast; exact div_mul_cancel₀ _ (by exact_mod_cast hn)
  · push_cast; exact h

theorem Rep.unique (h : Rep x a) (g : Rep x b) : a = b := by
  obtain ⟨m,n,_,hn,e,r⟩ := h
  obtain ⟨u,v,_,hv,f,s⟩ := g
  have eq : m*v = u*n := by
    have q : (m:ℚ)*v = (u:ℚ)*n := by rw [← e,← f]; ring
    exact_mod_cast q
  have z := congrArg (Int.cast (R := (ZMod M))) eq
  rw [Int.cast_mul,Int.cast_mul,r,s] at z
  exact (hn.mul hv).mul_right_cancel (by rw [← mul_assoc,z]; ring)

theorem Rep.neg (h : Rep x a) : Rep (-x) (-a) := by
  obtain ⟨m,n,v,hn,e,r⟩ := h
  exact ⟨-m,n,v,hn,by rw [Int.cast_neg,neg_mul,e],by rw [Int.cast_neg,neg_mul,r]⟩

theorem Rep.add (h : Rep x a) (g : Rep y b) : Rep (x+y) (a+b) := by
  obtain ⟨m,n,vn,hn,e,r⟩ := h
  obtain ⟨u,v,vv,hv,f,s⟩ := g
  refine ⟨m*v+u*n,n*v,mul_ne_zero vn vv,by rw [Int.cast_mul]; exact hn.mul hv,?_,?_⟩
  · push_cast; rw [← e,← f]; ring
  · push_cast; rw [r,s]; ring

theorem Rep.mul (h : Rep x a) (g : Rep y b) : Rep (x*y) (a*b) := by
  obtain ⟨m,n,vn,hn,e,r⟩ := h
  obtain ⟨u,v,vv,hv,f,s⟩ := g
  refine ⟨m*u,n*v,mul_ne_zero vn vv,by rw [Int.cast_mul]; exact hn.mul hv,?_,?_⟩
  · push_cast; rw [← e,← f]; ring
  · push_cast; rw [r,s]; ring

theorem Rep.pow (h : Rep x a) (n : ℕ) : Rep (x^n) (a^n) := by
  induction n with
  | zero => simpa using Rep.nat 1
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Rep.reduce {q : ℕ} (h : Rep x a) (d : q ∣ M) :
    Rep x (ZMod.castHom d (ZMod q) a) := by
  obtain ⟨m,n,nz,u,e,r⟩ := h
  have v := u.map (ZMod.castHom d (ZMod q))
  have s := congrArg (ZMod.castHom d (ZMod q)) r
  rw [map_mul,map_intCast,map_intCast] at s
  exact ⟨m,n,nz,by simpa using v,e,by simpa using s⟩

theorem Rep.project {q n : ℕ} (h : Rep x (n : (ZMod M))) (d : q ∣ M) : Rep x (n : ZMod q) := by
  simpa using h.reduce d

theorem project {m r w p d : ℕ} (hr : m ≡ r [MOD M])
    (pd : p ∣ d) (dm : d ∣ M) (hd : 0 < d) (he : Even d)
    (h : derMod d (r%d)%p = w%p) : numDerangements m ≡ w [MOD p] := by
  change numDerangements m % p = w % p
  rw [← Nat.mod_mod_of_dvd _ pd,der_period d m hd he,show m%d = r%d from hr.of_dvd dm,h]

theorem natural {ns : List ℕ} (fact : M ∣ (265:ℕ).factorial)
    (seeds : ∀ i ∈ [0,1,2,3,4,6,9,24,(6:ℕ).factorial,(9:ℕ).factorial,(24:ℕ).factorial], i%M ∈ ns)
    (closed : ∀ r ∈ ns, ∀ n : ℕ, n ≡ r [MOD M] → ∃ t ∈ ns, numDerangements n ≡ t [MOD M])
    {n : ℕ} (w : Writes 1 n) : ∃ t ∈ ns, n ≡ t [MOD M] := by
  have seed (a : ℕ) (h : a ∈ [0,1,2,3,4,6,9,24,(6:ℕ).factorial,(9:ℕ).factorial,(24:ℕ).factorial]) :
      ∃ t ∈ ns, a ≡ t [MOD M] := ⟨_,seeds _ h,(Nat.mod_mod _ _).symm⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 265 ≤ n
    · obtain ⟨m,wm,p⟩ := w.origin hn
      have hm := p.input hn
      have lt := (p.bounds hm).2.2
      rcases p with rfl|rfl
      · by_cases hi : 265 ≤ m
        · obtain ⟨t,mt,ht⟩ := seed 0 (by decide)
          exact ⟨t,mt,(Nat.modEq_zero_iff_dvd.mpr
            (dvd_trans fact (Nat.factorial_dvd_factorial hi))).trans ht⟩
        have := wm.oneShape.natural.size
        obtain rfl|rfl|rfl : m = 6 ∨ m = 9 ∨ m = 24 := by omega
        all_goals exact seed _ (by decide)
      · obtain ⟨r,rr,hr⟩ := ih _ lt wm
        exact closed r rr m hr
    have := w.oneShape.natural.size
    obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
        n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=6 ∨ n=9 ∨ n=24 := by omega
    all_goals exact seed _ (by decide)

theorem target {ts : List ℕ} {u L : ℕ} (start : Family.N L ≡ u [MOD M])
    (mem : u ∈ ts) (orbit : ∀ x ∈ ts, x^2%M ∈ ts) (k : ℕ) :
    ∃ r ∈ ts, (Family.N L)^(2^k : ℕ) ≡ r [MOD M] := by
  induction k with
  | zero => exact ⟨u,mem,by rw [pow_zero,pow_one]; exact start⟩
  | succ k ih =>
    obtain ⟨r,rr,hr⟩ := ih
    rw [pow_succ,pow_mul]
    exact ⟨_,orbit _ rr,(hr.pow 2).trans (Nat.mod_mod _ _).symm⟩

end ThreeFours.QDomain.Checks

/-! A finite projection of the two independent squaring orbits. -/
namespace ThreeFours.QDomain.Depth
open Nat Checks

/-- CRT interpolation proposes the small orbits. No correctness property of
this code is assumed. The kernel checks the initial states and closure. -/
def crt (ps : List ℕ) (f : ℕ → ℕ) : ℕ :=
  (ps.map fun q =>
    let u := ps.prod / q
    u * (((List.range q).find? fun i => u*i%q == 1).getD 0) * f q).sum % ps.prod

def period (q : ℕ) : ℕ := if q%2=0 then q else 2*q
def advance (q r : ℕ) : ℕ := derMod (period q) (r % period q) % q
def seeds := [0,1,2,3,4,6,9,24,(6:ℕ).factorial,(9:ℕ).factorial,(24:ℕ).factorial]

def close (f : ℕ → ℕ) (fuel : ℕ) (init : List ℕ) : List ℕ :=
  init.foldl (fun seen a => Id.run do
    let mut rs := seen
    let mut x := a
    for _ in [:fuel] do
      if x ∈ rs then break
      rs := x :: rs
      x := f x
    return rs) []

def edges (ps : List ℕ) : List (ℕ × ℕ) :=
  let step := fun r => crt ps fun q => advance q r
  let ns := close step 500 (seeds.map (· % ps.prod))
  (ns.mergeSort (· ≤ ·)).map fun r => (r,step r)

def targets (ps : List ℕ) : List ℕ :=
  let init := crt ps (fun q => if q%2=0 then 0 else Family.residue q)
  (close (fun x => x*x%ps.prod) 24 [init]).reverse

def frac (ps : List ℕ) (a b : ℕ) : ℕ :=
  crt ps fun q => a * (((List.range q).find? fun i => i*b%q == 1).getD 0)

structure Chart where
  parts : List ℕ
  states : List (ℕ × ℕ)
  ts : List ℕ
  f : ℕ
  g : ℕ
  h : ℕ

namespace Chart
variable (c : Chart)
def M := c.parts.prod
def ns := c.states.map Prod.fst
def mag := c.f :: c.g :: c.h :: c.ns

def Closed : Prop :=
  c.parts.Pairwise Coprime ∧ c.M ∣ (265:ℕ).factorial ∧
  (∀ q ∈ c.parts, 0 < period q ∧ Even (period q) ∧ q ∣ period q ∧ period q ∣ c.M) ∧
  (∀ n ∈ seeds, n%c.M ∈ c.ns) ∧
  (∀ t ∈ c.states, t.2 ∈ c.ns ∧ ∀ q ∈ c.parts, advance q t.1 = t.2%q) ∧
  Coprime 5 c.M ∧ Coprime 9 c.M ∧ Coprime 3 c.M ∧
  (2:ZMod c.M) = c.f*5 ∧ (4:ZMod c.M) = c.g*9 ∧ (2:ZMod c.M) = c.h*3

instance : Decidable c.Closed := by unfold Closed; infer_instance

def Good : Prop := c.Closed ∧
  c.ts.headD 0 ∈ c.ts ∧
  (∀ q ∈ c.parts, (q ∣ 512 ∧ c.ts.headD 0 % q = 0) ∨
     (q ∈ Family.tests ∧ Family.residue q = c.ts.headD 0 % q)) ∧
  (∀ t ∈ c.ts, t^2%c.M ∈ c.ts)

instance : Decidable c.Good := by unfold Good; infer_instance

variable {c}
theorem Closed.digit (ok : c.Closed) {x : ℚ} (w : Atom x) :
    ∃ r ∈ c.mag, Rep |x| (r:ZMod c.M) := by
  obtain ⟨co,f,pr,init,step,cp,cn,ct,u,v,t⟩ := ok
  rcases magnitude w with ⟨n,g,e⟩|e|e|e
  · have cl : ∀ a ∈ c.ns, ∀ b : ℕ, b ≡ a [MOD c.M] →
        ∃ i ∈ c.ns, numDerangements b ≡ i [MOD c.M] := by
      intro a ha b hb
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      obtain ⟨hz',eq⟩ := step z hz
      refine ⟨z.2,hz',(modEq_list_prod_iff co).mpr fun i => ?_⟩
      have l := c.parts.get_mem i
      obtain ⟨pos,ev,d,d'⟩ := pr _ l
      exact Checks.project hb d d' pos ev (eq _ l)
    obtain ⟨a,ma,ha⟩ := Checks.natural f init cl g
    refine ⟨a,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ma)),?_⟩
    rw [e,← (ZMod.natCast_eq_natCast_iff n a c.M).mpr ha]
    exact Rep.nat _
  · rw [e]; exact ⟨c.f,by simp [mag],Rep.fraction 2 5 (by decide) cp (by simpa using u)⟩
  · rw [e]; exact ⟨c.g,by simp [mag],Rep.fraction 4 9 (by decide) cn (by simpa using v)⟩
  · rw [e]; exact ⟨c.h,by simp [mag],Rep.fraction 2 3 (by decide) ct (by simpa using t)⟩

theorem Good.hit (ok : c.Good) {L : ℕ} (hl : 9 ≤ L) (k : ℕ) :
    ∃ t ∈ c.ts, Rep ((Family.N L:ℚ)^(2^k:ℕ)) (t:ZMod c.M) := by
  obtain ⟨cl,mem,start,loop⟩ := ok
  have co := cl.1
  have st : Family.N L ≡ c.ts.headD 0 [MOD c.M] := by
    refine (modEq_list_prod_iff co).mpr fun i => ?_
    rcases start _ (c.parts.get_mem i) with ⟨d,a⟩|⟨d,a⟩
    · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_trans d (family_test hl).bits)).trans a.symm
    exact (Family.at_test L d).1.trans a
  obtain ⟨t,mt,e⟩ := Checks.target st mem loop k
  refine ⟨t,mt,?_⟩
  rw [← (ZMod.natCast_eq_natCast_iff _ _ c.M).mpr e]
  push_cast
  exact (Rep.nat _).pow _

end Chart
end ThreeFours.QDomain.Depth

namespace ThreeFours.QDomain.Depth
open Checks

/-- Squaring is cheaper to evaluate in the finite ring than an unreduced power. -/
def sqIter {R : Type*} [Monoid R] (x : R) : ℕ → R
  | 0 => x
  | n+1 => let y := sqIter x n; y * y

theorem sqIter_eq {R : Type*} [Monoid R] (x : R) (n : ℕ) :
    sqIter x n = x^(2^n : ℕ) := by
  induction n with
  | zero => simp [sqIter]
  | succ n ih => rw [sqIter,ih,pow_succ (2 : ℕ),pow_mul,sq]

/-- Every inner orbit from a point on the translated outer orbit is tested
for its transient and one period. The two indices are independent. -/
def Fibre {M : ℕ} (test : ZMod M → Prop) (x : ZMod M) : Prop :=
  sqIter x 15 = sqIter x 3 ∧ ∀ i : Fin 15, test (sqIter x i.val)

instance {M : ℕ} (test : ZMod M → Prop) [DecidablePred test] (x : ZMod M) :
    Decidable (Fibre test x) := by unfold Fibre; infer_instance

theorem Fibre.all {M : ℕ} {test : ZMod M → Prop} {x : ZMod M}
    (h : Fibre test x) (s : ℕ) : test (x^(2^s : ℕ)) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s < 15
    · rw [← sqIter_eq]; exact h.2 ⟨s,hs⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hs)
    have e := h.1
    rw [sqIter_eq,sqIter_eq] at e
    rw [pow_add,pow_mul,e,← pow_mul,← pow_add]
    exact ih _ (by omega)

/-- A translated target has one of the tested residues, up to sign. -/
theorem translated {c : Chart} (ok : c.Good) {test : ZMod c.M → Prop}
    (cover : ∀ t ∈ c.ts, ∀ z ∈ c.mag, test ((t:ZMod c.M)+z) ∧ test ((t:ZMod c.M)-z))
    {L : ℕ} (hl : 9 ≤ L) (k : ℕ) {Z B : ℚ} (hz : Atom Z)
    (cut : |B| = |(Family.N L:ℚ)^(2^k:ℕ) + Z|) :
    ∃ b, test b ∧ (Rep B b ∨ Rep B (-b)) := by
  obtain ⟨t,mt,ht⟩ := ok.hit hl k
  obtain ⟨z,mz,hz'⟩ := ok.1.digit hz
  obtain ⟨a,ha,e⟩ : ∃ a : ZMod c.M, Rep ((Family.N L:ℚ)^(2^k:ℕ) + Z) a ∧ test a := by
    rcases abs_choice Z with u|u
    · rw [u] at hz'
      exact ⟨_,ht.add hz',(cover _ mt _ mz).1⟩
    · rw [u] at hz'
      have v := hz'.neg
      rw [neg_neg] at v
      exact ⟨_,ht.add v,by rw [← sub_eq_add_neg]; exact (cover _ mt _ mz).2⟩
  rcases abs_eq_abs.mp cut with rfl|rfl
  · exact ⟨_,e,.inl ha⟩
  exact ⟨_,e,.inr ha.neg⟩

theorem rectangle {c : Chart} (ok : c.Good) {test : ZMod c.M → Prop}
    (flip : ∀ a, test a → test (-a))
    (cover : ∀ t ∈ c.ts, ∀ z ∈ c.mag,
      Fibre test ((t:ZMod c.M)+z) ∧ Fibre test ((t:ZMod c.M)-z))
    {L : ℕ} (hl : 9 ≤ L) (k s : ℕ) {Z B : ℚ} (hz : Atom Z)
    (cut : |B| = |(Family.N L:ℚ)^(2^k:ℕ) + Z|) :
    ∃ b, Rep B b ∧ test (b^(2^s:ℕ)) := by
  obtain ⟨a,e,ha|ha⟩ := translated ok (test:=Fibre test) cover hl k hz cut
  · exact ⟨a,ha,e.all s⟩
  refine ⟨-a,ha,?_⟩
  rcases Nat.even_or_odd (2^s) with f|f
  · rw [f.neg_pow]; exact e.all _
  rw [f.neg_pow]; exact flip _ (e.all _)

end ThreeFours.QDomain.Depth

namespace ThreeFours.QDomain.Depth

/-- Propose a separator for two finite sets using three bit lookups.
Each key gives one linear equation over the two-element field. Peel off
equations with a variable used just once, then solve in reverse order.
The kernel independently checks every needed output of the separator. -/
def separate (a b c : ℕ) (yes no : List ℕ) : ℕ × ℕ × ℕ := Id.run do
  let keys := Std.HashSet.ofList ((yes.map (2*·+1)) ++ (no.map (2*·)))
  let vertices := fun x => [x%a,a+x%b,a+b+x%c]
  let mut graph := Array.replicate (a+b+c) ((0,0) : ℕ × ℕ)
  for key in keys do
    for i in vertices (key/2) do
      graph := graph.modify i fun (deg,sum) => (deg+1,sum+key)
  let mut stack := []
  for i in [:a+b+c] do
    if graph[i]!.1 = 1 then stack := i :: stack
  let mut order := []
  for _ in [:a+b+c] do
    let i :: rest := stack | break
    stack := rest
    let (deg,key) := graph[i]!
    if deg ≠ 1 then continue
    order := (i,key) :: order
    for j in vertices (key/2) do
      graph := graph.modify j fun (d,s) => (d-1,s-key)
      if graph[j]!.1 = 1 then stack := j :: stack
  let mut bits := Array.replicate (a+b+c) false
  for (i,key) in order do
    let mut bit := key%2 == 1
    for j in vertices (key/2) do bit := bit ^^ bits[j]!
    bits := bits.set! i bit
  let pack := fun i n => (List.range n).foldl (fun x j =>
    if bits[i+j]! then x ||| (1 <<< j) else x) (0:ℕ)
  return (pack 0 a,pack a b,pack (a+b) c)

def key (m x : ℕ) := min (x%m) ((m-x%m)%m)

def points (c : Chart) : List ℕ :=
  c.ts.flatMap fun t => c.mag.flatMap fun z =>
    [t+z,t+c.M-z].flatMap fun b => (List.range 15).map fun i =>
      key c.M (sqIter (b:ZMod c.M) i).val

end ThreeFours.QDomain.Depth

/-! ## Residues for the additive cases -/

namespace ThreeFours.QDomain.Sieve

open Checks Depth
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
def ps := [32,7,11,13,31,41,61,19,43]
def atlas : Chart := ⟨ps,eval% edges ps,eval% Depth.targets ps,
    eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : atlas.Good := by decide +kernel
abbrev M := atlas.M
abbrev mag := atlas.mag

def exps : List Nat := [
  0, 1, 2, 3, 4, 6, 9, 24, 216, 265, 504, 505, 576, 720, 721, 1009, 1441, 1489, 1729, 1800,
  1945, 2016, 2304, 2456]

def reps : List Nat := [
  0, 1, 2, 3, 4, 2520, 2521, 2522, 2523, 2524, 2526, 2529, 2544, 2736, 2785, 3024, 3025, 3096,
  3240, 3241, 3529, 3961, 4009, 4249, 4320, 4465, 4536, 4824, 4976]

def inverses : List Nat := eval% (mag.filter (fun y => y.gcd M == 1)).map fun y =>
  Depth.frac ps 1 y

def bases := mag ++ inverses
def bits : ℕ × ℕ × ℕ := eval% Depth.separate 23743 21121 22501 (Depth.points atlas)
  (((mag.flatMap fun a => mag.flatMap fun b => [a+b, a+M-b, a*b]) ++
    ((List.range 62).map Nat.factorial) ++
    [44,811598973790,81159897379,901776637544,901776637540] ++
    (bases.flatMap fun x => reps.map fun n => ((x : ZMod M)^n).val)).map (Depth.key M))

def tag (x : ℕ) : Bool :=
  bits.1.testBit (x%23743) ^^ bits.2.1.testBit (x%21121) ^^ bits.2.2.testBit (x%22501)

def smallMask (p : ℕ) : ℕ :=
  (bases.flatMap fun a => [a^2,a^4]).foldl (fun m x => m ||| (1 <<< (Depth.key M x % p))) 0

def smallTag (n : ℕ) : Bool :=
  (eval% smallMask 8137).testBit (n%8137) && (eval% smallMask 8191).testBit (n%8191) &&
  (eval% smallMask 8209).testBit (n%8209) && (eval% smallMask 8231).testBit (n%8231) &&
  (eval% smallMask 8233).testBit (n%8233)

abbrev R := ZMod M

def small (x : R) : Bool := smallTag (min x.val (-x).val)

def side (x : R) : Bool :=
  tag (min x.val (-x).val) && !small (x^3) && !small (x^5) && !small (x^9)

@[simp] theorem side_neg (x : R) : side (-x) = side x := by
  have f (m : ℕ) (hm : Odd m) : small ((-x)^m) = small (x^m) := by
    rw [hm.neg_pow]; simp only [small,neg_neg,min_comm]
  rw [side,neg_neg,min_comm (-x).val,f 3 (by decide),f 5 (by decide),f 9 (by decide)]
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 60000000

theorem right : ∀ a ∈ mag, ∀ b ∈ mag,
    side ((a:R)+b) = false ∧ side ((a:R)-b) = false ∧ side ((a:R)*b) = false := by
  decide +kernel

theorem units : ∀ a ∈ mag, Nat.Coprime a M → ∃ d ∈ inverses, (a:R)*d = 1 := by
  decide +kernel

theorem fact_right : ∀ a : Fin 62, side ((a.val.factorial : ℕ):R) = false := by
  decide +kernel

def Pass (x : R) : Prop := side x = true
instance : DecidablePred Pass := fun x => by unfold Pass; infer_instance

theorem left : ∀ t ∈ atlas.ts, ∀ z ∈ atlas.mag,
    Fibre Pass ((t:R)+z) ∧ Fibre Pass ((t:R)-z) := by
  iterate 4 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

variable {x y : ℚ}
theorem unsigned (w : Atom x) : ∃ t ∈ mag, Rep |x| (t:R) := ok.1.digit w

theorem digit (w : Atom x) : ∃ t ∈ mag, Rep x (t:R) ∨ Rep x (- (t:R)) := by
  obtain ⟨t,tm,h⟩ := unsigned w
  refine ⟨t,tm,?_⟩
  rcases abs_choice x with e|e
  · exact Or.inl (e ▸ h)
  · right; simpa only [e,neg_neg] using h.neg

def Mark (x : ℚ) (c : Bool) : Prop := ∃ a : R, Rep x a ∧ side a = c

theorem Mark.conflict (h : Mark x true) (g : Mark x false) : False := by
  obtain ⟨_,u,c⟩ := h
  obtain ⟨_,v,d⟩ := g
  rw [u.unique v,d] at c
  contradiction

theorem Mark.of_abs {c : Bool} (h : Mark x c) (e : |y| = |x|) : Mark y c := by
  rcases abs_eq_abs.mp e with rfl|rfl
  · exact h
  obtain ⟨a,u,v⟩ := h
  exact ⟨-a,u.neg,by rw [side_neg,v]⟩

theorem Mark.outer {L s : ℕ} {u : ℚ} (hl : 9 ≤ L) (w : Atom x)
    (g : Outer (Family.N L) (x+y)) (e : |u| = |y|^(2^s : ℕ)) : Mark u true := by
  obtain ⟨k,h⟩ := g
  let T : ℚ := (Family.N L : ℚ)^(2^k : ℕ)
  obtain ⟨z,wz,hz⟩ : ∃ z : ℚ, Atom z ∧ |y| = |T+z| := by
    change |x+y| = T at h
    rcases abs_choice (x+y) with f|f
    · exact ⟨-x,w.neg,by rw [← h,f]; ring_nf⟩
    · exact ⟨x,w,by rw [← h,f]; ring_nf; simp⟩
  obtain ⟨b,hb,hp⟩ := rectangle ok (test := Pass)
    (by intro a; unfold Pass; rw [side_neg]; exact id) left hl k s wz hz
  exact Mark.of_abs (x := y^(2^s:ℕ)) ⟨_,hb.pow _,hp⟩ (by rw [e,abs_pow])

end ThreeFours.QDomain.Sieve

/-! Any nonnegative one-4 exponent can be replaced by one of 29
representatives on the allowed bases and their modular inverses.
The five small exponents are kept separately because of nonunits. -/
namespace ThreeFours.QDomain.Sieve

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem closedIndex : ∀ t ∈ exps, derMod 2520 t ∈ exps := by decide +kernel

theorem exp_residue {n : ℕ} (w : Writes 1 n) : n%2520 ∈ exps := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 265 ≤ n
    · obtain ⟨m,wm,p⟩ := w.origin hn
      have hm := p.input hn
      have lt := (p.bounds hm).2.2
      rcases p with rfl|rfl
      · by_cases hi : 9 ≤ m
        · have d : 2520 ∣ m.factorial :=
            dvd_trans (show 2520 ∣ Nat.factorial 9 by decide) (Nat.factorial_dvd_factorial hi)
          rw [Nat.mod_eq_zero_of_dvd d]
          decide
        have := wm.oneShape.natural.size
        obtain rfl : m = 6 := by omega
        decide
      · rw [der_period 2520 m (by decide) (by decide)]
        exact closedIndex _ (ih _ lt wm)
    have := w.oneShape.natural.size
    obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
        n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=6 ∨ n=9 ∨ n=24 := by omega
    all_goals decide

private theorem period : ∀ a ∈ bases, a^2525%M = a^5%M := by decide +kernel

theorem reduce_index {a n : ℕ} (ha : a ∈ bases) (w : Writes 1 n) :
    ∃ k ∈ reps, (a : ZMod M)^n = (a : ZMod M)^k := by
  by_cases hn : n < 5
  · exact ⟨n,by interval_cases n <;> decide,rfl⟩
  have p : (a : ZMod M)^2525 = (a : ZMod M)^5 := by
    rw [← Nat.cast_pow,← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr (period a ha)
  have loop (m : ℕ) (hm : 5 ≤ m) (t : ℕ) :
      (a : ZMod M)^(m + 2520*t) = (a : ZMod M)^m := by
    induction t with
    | zero => simp
    | succ i ih =>
      rw [show m + 2520*(i+1) = m + 2520*i - 5 + 2525 by omega, pow_add, p,
        ← pow_add,Nat.sub_add_cancel (by omega)]
      exact ih
  have mem : ∀ b ∈ exps, 2520+b ∈ reps := by decide +kernel
  refine ⟨2520+n%2520,mem _ (exp_residue w),?_⟩
  have h := loop n (by omega) 1
  have r := loop (2520+n%2520) (by omega) (n/2520)
  rw [show 2520+n%2520+2520*(n/2520) = n+2520*1 by omega,h] at r
  exact r

end ThreeFours.QDomain.Sieve

/-! A rational power formed with two 4s cannot complete the final
sum. Negative exponents require a modular inverse only after its
existence has been deduced from the rational equality. -/
namespace ThreeFours.QDomain.Sieve
open Checks

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem table : ∀ a ∈ bases, ∀ n ∈ reps, side ((↑(a^n:ℕ)):R) = false := by
  decide +kernel

private theorem fractions : ∀ a ∈ bases, small ((a:R)^2) = true ∧ small ((a:R)^4) = true := by
  decide +kernel

theorem index_shape {v : ℚ} (w : Atom v) :
    (v.den = 1 ∧ Writes 1 v.num.natAbs) ∨
    ((v.den = 3 ∨ v.den = 5 ∨ v.den = 9) ∧ (v.num.natAbs = 2 ∨ v.num.natAbs = 4)) := by
  have g : |v|.den = v.den ∧ |v|.num.natAbs = v.num.natAbs := by
    rcases abs_choice v with h|h <;> simp [h]
  rw [← g.1,← g.2]
  rcases magnitude w with ⟨n,h,e⟩|e|e|e
  · rw [e]; left; simpa
  all_goals rw [e]; right; decide +kernel

private theorem reduce_power {x u v : ℚ} {r : R} (h : Rep u r) (wx : Atom x)
    (hx : 0 < x) (eq : u^v.den = x^v.num) :
    ∃ a ∈ bases, r^v.den = (a:R)^v.num.natAbs := by
  obtain ⟨a,ma,ha⟩ := unsigned wx
  rw [abs_of_pos hx] at ha
  have hv := h.pow v.den
  rw [eq] at hv
  cases e : v.num with
  | ofNat n =>
    rw [e,Int.ofNat_eq_natCast,zpow_natCast] at hv
    exact ⟨a,List.mem_append_left _ ma,hv.unique (ha.pow n)⟩
  | negSucc n =>
    rw [e,zpow_negSucc] at hv
    have q := (ha.pow (n+1)).mul hv
    rw [mul_inv_cancel₀ (by positivity)] at q
    have one : (a:R)^(n+1) * r^v.den = 1 := q.unique (by simpa using Rep.nat (M:=M) 1)
    have unit : IsUnit ((a:R)^(n+1)) :=
      isUnit_of_mul_isUnit_left (y := r^v.den) (by rw [one]; exact isUnit_one)
    have ua := (isUnit_pow_iff (by omega : n+1 ≠ 0)).mp unit
    obtain ⟨d,md,hd⟩ := units a ma ((ZMod.isUnit_iff_coprime _ _).mp ua)
    refine ⟨d,List.mem_append_right _ md,unit.mul_left_cancel ?_⟩
    change (a:R)^(n+1)*r^v.den = (a:R)^(n+1)*(d:R)^(n+1)
    rw [one,← mul_pow,hd,one_pow]

theorem Mark.power {x v u : ℚ} (h : Mark u true) (wx : Atom x) (wv : Atom v)
    (hx : 0 < x) (eq : u^v.den = x^v.num) : False := by
  obtain ⟨r,hr,tr⟩ := h
  obtain ⟨a,ma,p⟩ := reduce_power hr wx hx eq
  rcases index_shape wv with ⟨d,w⟩|⟨d,b⟩
  · obtain ⟨k,mk,z⟩ := reduce_index ma w
    have v := table _ ma _ mk
    rw [Nat.cast_pow,← z,← p,d,pow_one,tr] at v
    contradiction
  · have u : small (r^v.den) = true := by
      rw [p]
      rcases b with b|b
      · rw [b]; exact (fractions _ ma).1
      · rw [b]; exact (fractions _ ma).2
    rcases d with d|d|d <;> rw [d] at u <;> simp [side,u] at tr

end ThreeFours.QDomain.Sieve

/-! Any even positive subfactorial is a nonsquare. Divisibility by a
power of 59 forces an arbitrary subfactorial input to be at least that
large. These statements require no grammar condition on the input. -/
namespace ThreeFours.QDomain.Der
open Nat
local notation "D" => numDerangements
local instance qd59 : Fact (Nat.Prime 59) := ⟨by decide⟩

theorem nonsquare {m : ℕ} (hm : D m ≠ 0) (ev : 2 ∣ D m) : ¬IsSquare (D m) := by
  have odd : m%2 = 1 := by have := Cancel.derParity m; omega
  have lg : 3 ≤ m := by
    by_contra! h
    obtain rfl : m = 1 := by omega
    exact hm (by decide)
  have both : m ∣ D m + 1 ∧ m-2 ∣ D m + 1 := by
    rw [Cancel.der_odd odd]
    refine ⟨dvd_mul_right _ _,dvd_mul_of_dvd_right ?_ _⟩
    obtain ⟨i,rfl⟩ : ∃ i, m=i+3 := ⟨m-3,by omega⟩
    change i+1 ∣ D (i+2)
    rw [numDerangements_add_two]
    exact dvd_mul_right _ _
  obtain ⟨b,hb,d⟩ : ∃ b : ℕ, b%4=3 ∧ b ∣ D m + 1 := by
    by_cases h : m%4 = 3
    · exact ⟨m,h,both.1⟩
    exact ⟨m-2,by omega,both.2⟩
  have hj : jacobiSym (-1) b = -1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four hb]
  rintro ⟨n,e⟩
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
  rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at z
  exact ⟨(n:ZMod b),by push_cast; exact (eq_neg_of_add_eq_zero_left z).symm⟩

private theorem residue (m : ℕ) (h : 59 ∣ D m) : m%118=1 ∨ m%118=60 := by
  have f : ∀ a : Fin 118, 59 ∣ derMod 118 a.val → a.val=1 ∨ a.val=60 := by
    decide +kernel
  apply f ⟨m%118,by omega⟩
  change 59 ∣ derMod 118 (m%118)
  rw [← der_period _ _ (by decide) (by decide)]
  exact (Nat.dvd_mod_iff (by decide : 59 ∣ 118)).mpr h

theorem bound {m : ℕ} (hm : D m ≠ 0) (h : 0 < padicValNat 59 (D m)) :
    59 ^ padicValNat 59 (D m) ≤ m := by
  have r := residue m (padicValNat.dvd_of_ne_zero h.ne')
  have lg : 2 ≤ m := by
    by_contra! e
    obtain rfl : m = 1 := by omega
    exact hm (by decide)
  obtain ⟨k,rfl⟩ : ∃ k, m=k+2 := ⟨m-2,by omega⟩
  have u : ¬59 ∣ D k + D (k+1) := by
    have d : 59 ∣ 118 := by decide
    rw [← (Nat.dvd_mod_iff d),Nat.add_mod,der_period 118 _ (by decide) (by decide),
      der_period 118 _ (by decide) (by decide)]
    rcases r with r|r
    · rw [show k%118=117 by omega,show (k+1)%118=0 by omega]
      decide +kernel
    · rw [show k%118=58 by omega,show (k+1)%118=59 by omega]
      decide +kernel
  rw [numDerangements_add_two,padicValNat.mul (by omega) (by intro e; rw [e] at u; simp at u),
    padicValNat.eq_zero_of_not_dvd u,add_zero]
  exact (Nat.le_of_dvd (by omega : 0 < k+1) pow_padicValNat_dvd).trans (by omega)

structure Strong (T : ℕ) : Prop where
  high : 4 ≤ padicValNat 59 T
  two : 1 ≤ padicValNat 2 T
  low : padicValNat 2 T ≤ padicValNat 59 T
  small : T^2 ≤ (59 ^ padicValNat 59 T)^3

theorem family {L : ℕ} (h : 9 ≤ L) : Strong (Family.N L) := by
  have a : padicValNat 2 (Family.N L) = L := by
    rw [← Nat.factorization_def _ Nat.prime_two,(Family.valuations L).1]
  have b : padicValNat 59 (Family.N L) = 1000*L+1 := by
    rw [← Nat.factorization_def _ (by decide : Nat.Prime 59),(Family.valuations L).2]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [b]
  obtain ⟨c,_,hc,_,e⟩ := Family.multiplier L
  have ub : c ≤ 59^300 := hc.le.trans (by decide +kernel)
  rw [e,Family.scale]
  calc
    _ ≤ (59^L * 59^(1000*L+1) * 59^300)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by decide) _)) ub) _
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

variable {T m : ℕ}

theorem Strong.pow (t : Strong T) {d : ℕ} (hd : 0 < d) : Strong (T^d) := by
  constructor <;> simp only [padicValNat.pow]
  · exact t.high.trans (Nat.le_mul_of_pos_left _ hd)
  · exact t.two.trans (Nat.le_mul_of_pos_left _ hd)
  · exact Nat.mul_le_mul_left _ t.low
  · rw [← pow_mul T,mul_comm d 2,pow_mul T,mul_comm d (padicValNat 59 T),pow_mul (59:ℕ),
      ← pow_mul (59 ^ padicValNat 59 T),mul_comm d 3,pow_mul (59 ^ padicValNat 59 T)]
    exact Nat.pow_le_pow_left t.small _

theorem Strong.big (t : Strong T) : 59^4 ≤ T :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (by intro e; have := t.high; simp [e] at this))
    ((padicValNat_dvd_iff_le (by intro e; have := t.high; simp [e] at this)).mpr t.high)

theorem Strong.input (t : Strong T) (hm : D m ≠ 0)
    (g : padicValNat 59 T ≤ padicValNat 59 (D m)) : 10000 ≤ m ∧ T^2 ≤ m^3 := by
  have l := bound hm (lt_of_lt_of_le (by have := t.high; omega) g)
  have w := (Nat.pow_le_pow_right (by decide : 0 < 59) g).trans l
  exact ⟨le_trans (by decide : 10000 ≤ 59^4)
    ((Nat.pow_le_pow_right (by decide) t.high).trans w),t.small.trans (Nat.pow_le_pow_left w _)⟩

end ThreeFours.QDomain.Der


namespace ThreeFours.Cancel.Window
open Nat
local notation "D" => numDerangements

/-- Only the last k steps of the recurrence matter modulo a divisor of k!. -/
def lastSteps (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _+1, 0 => 1%m
  | k+1, n+1 => ((n+1) * lastSteps m k n + (if n%2=0 then m-1 else 1)) % m

theorem error (m : ℕ) (hm : 0 < m) (k n : ℕ) :
    (D n : ZMod m) = lastSteps m k n + (n.descFactorial k : ZMod m) * D (n-k) := by
  induction k generalizing n with
  | zero => simp [lastSteps]
  | succ k ih =>
    cases n with
    | zero => simp [lastSteps,ZMod.natCast_mod]
    | succ n =>
      have h := congrArg (Int.cast : ℤ → ZMod m) (numDerangements_succ n)
      push_cast at h
      rw [h,ih,lastSteps,ZMod.natCast_mod,succ_descFactorial_succ,Nat.succ_sub_succ_eq_sub]
      push_cast
      split_ifs with he
      · rw [(Nat.even_iff.mpr he).neg_one_pow,Nat.cast_sub hm,ZMod.natCast_self]
        ring
      · rw [(show Odd n from Nat.odd_iff.mpr (by omega)).neg_one_pow]
        ring

theorem short (m : ℕ) (hm : 0 < m) (he : Even m) (k : ℕ) (d : m ∣ k.factorial)
    {n r : ℕ} (e : n ≡ r [MOD m]) :
    D n ≡ lastSteps m k r [MOD m] := by
  have g : D n ≡ D r [MOD m] := by
    change D n % m = D r % m
    rw [der_period m n hm he,der_period m r hm he,show n%m=r%m from e]
  refine g.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
  rw [error m hm k r,(ZMod.natCast_eq_zero_iff _ _).mpr
    (dvd_trans d (Nat.factorial_dvd_descFactorial r k)),zero_mul,add_zero]

def M : ℕ := 134217728
def states : List ℕ :=
  [0, 1, 2, 3, 4, 6, 9, 24, 265, 720, 131073, 133496, 362880, 524288, 1048577, 1479408, 2686977,
   4480768, 5372928, 5424512, 6291456, 6815745, 7340032, 7864320, 7936000, 8388608, 8675328,
   10485761, 11534336, 12661329, 13482944, 13516801, 13926401, 14956032, 15073280, 15728640,
   16777217, 16844800, 17010689, 18087937, 18485505, 20028929, 22790144, 22898689, 23045632,
   23068672, 24182785, 25165824, 26214401, 29188096, 29360128, 29648897, 30677760, 32219137,
   32964608, 33341440, 33488896, 33554432, 33554433, 33816577, 34588929, 34979840, 35913729,
   36799233, 36962304, 37167104, 41680896, 41943041, 41949792, 42063872, 42091009, 42363393,
   42795009, 43046912, 43941889, 44146305, 44771329, 44806401, 45413249, 46541313, 46705313,
   48463873, 49012737, 50331648, 50331649, 50902016, 52428800, 53379073, 53581616, 53966976,
   54115520, 55365665, 55705600, 56463584, 58064896, 58720257, 61804161, 62488576, 62914560,
   63832064, 63963137, 64880641, 65437816, 65914881, 66489344, 66846720, 67108864, 67108865,
   68485120, 69477312, 71303169, 71868417, 71991297, 72168704, 72351744, 73400320, 75469312,
   75497473, 76928321, 77145089, 77594625, 77598721, 77856769, 77981184, 78143488, 79691776,
   79937536, 80216065, 80248832, 80926080, 81080321, 81506961, 82532865, 83886080, 83886081,
   84230145, 84340736, 84672512, 85594113, 86392833, 86425601, 88080385, 89466561, 89587712,
   91454464, 92274688, 92635136, 92976896, 94109696, 94968832, 95158273, 95408000, 96366592,
   96468992, 96676865, 96687872, 97808384, 98041856, 98230272, 100049921, 100663296, 100663297,
   101490689, 101711873, 102236160, 102367233, 102760449, 103284737, 103948289, 104529920,
   104824832, 104857601, 106334448, 107707969, 108003328, 108594305, 109051905, 110155329,
   110640736, 111345665, 111587328, 112687104, 112721921, 113246209, 113508833, 114819072,
   115343360, 115998721, 116248577, 116887040, 117440512, 117683488, 117719041, 117815297,
   118554625, 119392064, 119930880, 120193025, 120237313, 120586241, 121634816, 122572800,
   124256257, 124311697, 125140992, 125829120, 127926273, 129449984, 129885857, 130188289,
   132120577, 133927937]

def step (r : ℕ) : ℕ := lastSteps M 32 r

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem check : ∀ r ∈ states,
    step r ∈ states ∧
    (r%8 = 0 ∨ r%8 = 1 → 45*step r%M = 0 ∨ 45*step r%M = 45 ∨ 1080 < 45*step r%M) ∧
    step r%M ≠ factorial 6%M ∧ step r%M ≠ factorial 9%M ∧ step r%M ≠ factorial 24%M := by
  decide +kernel

theorem project {n r : ℕ} (e : n ≡ r [MOD M]) : D n ≡ step r [MOD M] :=
  short M (by decide) (by decide) 32 (by decide +kernel) e

theorem locate {a : ℕ} (w : Writes 1 a) : ∃ r ∈ states, a ≡ r [MOD M] :=
  QDomain.Checks.natural (dvd_trans (by decide +kernel : M ∣ factorial 32)
    (factorial_dvd_factorial (by decide : 32 ≤ 265))) (by decide +kernel)
    (fun r hr _ e => ⟨step r,(check r hr).1,project e⟩) w

theorem avoid {a : ℕ} (w : Writes 1 a) (ha : 8 ≤ a) :
    (45*D a%M = 0 ∨ 45*D a%M = 45 ∨ 1080 < 45*D a%M) ∧
    D a%M ≠ factorial 6%M ∧ D a%M ≠ factorial 9%M ∧ D a%M ≠ factorial 24%M := by
  obtain ⟨r,hr,e⟩ := locate w
  have er : a%8 = r%8 := e.of_dvd (by decide : 8 ∣ M)
  have he := w.oneShape.natural.mod8 ha
  have h := project e
  rw [show 45*D a%M = 45*step r%M from h.mul_left 45,show D a%M=step r%M from h]
  exact ⟨(check r hr).2.1 (by omega),(check r hr).2.2⟩

end ThreeFours.Cancel.Window

/-! If two different one-digit magnitudes have matching valuations at
2 and 59, their difference has bounded 2-adic divisibility. -/
namespace ThreeFours.Cancel
open Nat
local notation "D" => numDerangements

theorem der_low {a : ℕ} (h : 6 ≤ a) : 4 * padicValNat 2 (D a) ≤ a + 8 := by
  have est (k : ℕ) : 4*k ≤ 2^k + 8 := by
    induction k with
    | zero => decide
    | succ k ih =>
      by_cases hk : k ≤ 2
      · interval_cases k <;> decide
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
      rw [pow_succ]
      omega
  have := est (padicValNat 2 (D a))
  have := der_2 h
  omega

theorem big_gap {a b : ℕ} {Y : ℚ} (wa : Writes 1 a) (g : Entry b Y)
    (ha : 1000 ≤ a) (lt : b < a) : 2*b ≤ a := by
  by_cases hb : 265 ≤ b
  · have := digit_gap wa (g.big (by omega)).2.1 (by omega) lt; omega
  omega

private theorem diff_nat {n m k : ℕ} (lt : m < n)
    (le : (k:ℤ) ≤ padicValRat 2 ((n:ℚ)-m)) : m ≡ n [MOD 2^k] := by
  rw [← Nat.cast_sub lt.le, padicValRat.of_nat] at le
  exact (Nat.modEq_iff_dvd' lt.le).mpr
    ((padicValNat_dvd_iff_le (by omega : n-m ≠ 0)).mpr (by exact_mod_cast le))

private theorem diff_scaled {X Y : ℚ} {m n k : ℕ} (ex : 45*X = n) (ey : 45*Y = m)
    (lt : Y < X) (le : (k:ℤ) ≤ padicValRat 2 (X-Y)) : m ≡ n [MOD 2^k] := by
  have mn : m < n := by exact_mod_cast (show (m:ℚ) < n by linarith)
  apply diff_nat mn
  have z : padicValRat 2 45 = 0 := by
    simpa using (show padicValRat 2 (45:ℕ) = 0 by
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (by decide)]; rfl)
  rw [← ex,← ey,← mul_sub,padicValRat.mul (by decide) (sub_ne_zero.mpr lt.ne'),z,zero_add]
  exact le

private theorem small_gap {a k : ℕ} (w : Writes 1 a) (ha : 1000 ≤ a)
    {Y : ℚ} (g : Entry 0 Y) (lt : Y < D a)
    (le : (k:ℤ) ≤ padicValRat 2 ((D a:ℚ)-Y)) : 2^k ≤ 2*a + 134217728 := by
  by_cases l : k < 27
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 27 by omega)
    omega
  obtain ⟨m,hm⟩ := g.scaled
  have lo : 1 ≤ m := by exact_mod_cast (show (1:ℚ) ≤ m by linarith [g.bounds.1])
  have hi : m ≤ 1080 := by
    have := g.bounds.2.1
    norm_num at this
    exact_mod_cast (show (m:ℚ) ≤ 1080 by linarith)
  have hc : m%Window.M = 45*D a%Window.M :=
    (diff_scaled (n := 45*D a) (by push_cast; rfl) hm lt le).of_dvd
      (show 2^27 ∣ 2^k from Nat.pow_dvd_pow 2 (by omega : 27 ≤ k))
  have hs := (Window.avoid w (by omega)).1
  rw [Nat.mod_eq_of_lt (by unfold Window.M; omega : m < Window.M)] at hc
  have eq : m = 45 := by omega
  have one : Y = 1 := by rw [eq] at hm; norm_num at hm; linarith
  have hlt : D 0 < D a := by
    rw [one] at lt
    exact_mod_cast (show (↑(D 0):ℚ) < D a by simpa using lt)
  exact (der_diff w (.inl rfl) (by omega) (.inl rfl) (by omega)
    (diff_nat hlt (by simpa [one] using le))).trans (by omega)

private theorem large_gap {a b k : ℕ} {X Y : ℚ}
    (x : Entry a X) (y : Entry b Y) (ha : 10000 ≤ a) (lt : Y < X)
    (e : padicValRat 2 X = padicValRat 2 Y) (r : padicValRat 59 X = padicValRat 59 Y)
    (le : (k:ℤ) ≤ padicValRat 2 (X-Y)) : 2^k ≤ 2*a + 134217728 := by
  have hi := x.index_le y lt.le
  obtain ⟨ax,wa,u,_,_⟩ := x.big (by omega)
  rcases u with rfl|rfl
  · rw [padicValRat.of_nat] at e
    have fa := fact2 a
    rcases Nat.eq_zero_or_pos b with rfl|hb
    · have := y.val (.inl rfl : 2 = 2 ∨ 2 = 59)
      omega
    obtain ⟨by',_,v,_,_⟩ := y.big hb
    rcases v with rfl|rfl
    · have l : b < a := hi.lt_of_ne (by rintro rfl; exact lt_irrefl _ lt)
      have := big_gap wa y (by omega) l
      rw [padicValRat.of_nat] at e
      have := padicValNat_factorial_lt_of_ne_zero 2 hb.ne'
      omega
    · rw [padicValRat.of_nat] at e
      have := der_low by'
      omega
  · rcases Nat.eq_zero_or_pos b with rfl|hb
    · exact small_gap wa (by omega) y lt le
    obtain ⟨by',wb,v,_,_⟩ := y.big hb
    rcases v with rfl|rfl
    · rw [padicValRat.of_nat,padicValRat.of_nat] at e r
      by_cases hl : 265 ≤ b
      · have := mixed_ne wa wb ax hl (by omega)
        omega
      have sm := wb.oneShape.natural.size
      by_cases small : k < 27
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 27 by omega)
        omega
      have l : b.factorial < D a := by exact_mod_cast lt
      have c : b.factorial%Window.M = D a%Window.M :=
        (diff_nat l le).of_dvd (show 2^27 ∣ 2^k from Nat.pow_dvd_pow 2 (by omega : 27 ≤ k))
      obtain ⟨i,j,k'⟩ := (Window.avoid wa (by omega)).2
      obtain rfl|rfl|rfl : b = 6 ∨ b = 9 ∨ b = 24 := by omega
      · exact (i c.symm).elim
      · exact (j c.symm).elim
      · exact (k' c.symm).elim
    · have l : b < a := hi.lt_of_ne (by rintro rfl; exact lt_irrefl _ lt)
      have hl : D b < D a := by exact_mod_cast lt
      exact (der_diff wa (.inr wb) (by omega) (.inr by') l (diff_nat hl le)).trans (by omega)

noncomputable def closeBound := 134217728 + 1080 * (10000:ℕ).factorial

theorem closeBound_eq : closeBound = 134217728 + 1080 * (10000:ℕ).factorial := rfl

/-- One constant works for all root depths and arbitrarily long unary chains. -/
theorem close_bound_explicit : ∃ C : ℕ, C = closeBound ∧ ∀ {a b k : ℕ} {X Y : ℚ}, Entry a X → Entry b Y → Y < X →
    padicValRat 2 X = padicValRat 2 Y → padicValRat 59 X = padicValRat 59 Y →
    (k:ℤ) ≤ padicValRat 2 (X-Y) → 2^k ≤ 2*a + C := by
  refine ⟨closeBound,rfl,?_⟩
  intro a b k X Y x y lt e r le
  rw [closeBound_eq]
  let R : ℕ := 10000
  by_cases ha : R < a
  · exact (large_gap x y (by dsimp [R] at ha; omega) lt e r le).trans (by omega)
  obtain ⟨n,ex⟩ := x.scaled
  obtain ⟨m,ey⟩ := y.scaled
  have hc := diff_scaled ex ey lt le
  have mn : m < n := by exact_mod_cast (show (m:ℚ) < n by linarith)
  have bound : n ≤ 1080*R.factorial := by
    have up : (a.factorial:ℚ) ≤ R.factorial := by exact_mod_cast Nat.factorial_le (le_of_not_gt ha)
    exact_mod_cast (show (n:ℚ) ≤ 1080*R.factorial by linarith [x.bounds.2.1])
  have := Nat.le_of_dvd (by omega : 0 < n-m) ((Nat.modEq_iff_dvd' mn.le).mp hc)
  dsimp [R] at bound
  omega

attribute [irreducible] closeBound

end ThreeFours.Cancel

/-! A subfactorial divisible by the target cannot be the target
times another factorial or subfactorial, even with arbitrary inputs. -/
namespace ThreeFours.QDomain.Der
open Nat
local notation "D" => numDerangements
local instance qdg59 : Fact (Nat.Prime 59) := ⟨by decide⟩
variable {T m a : ℕ}

theorem Strong.pos (t : Strong T) : 0 < T := by have := t.big; omega

private theorem skip (hm : 10000 ≤ m) (g : T^2 ≤ m^3) :
    T*(m-2).factorial < D m := by
  have bound : 3*T < m*(m-1) := by
    have u := Nat.pow_le_pow_left (show m ≤ 2*(m-1) by omega) 2
    have p := Nat.mul_le_mul_left (m^2) u
    have a := Nat.mul_lt_mul_of_pos_right (show 36 < m by omega) (by positivity : 0 < m^3)
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    nlinarith only [p,a,this,g]
  have z := Nat.mul_lt_mul_of_pos_right bound (Nat.factorial_pos (m-2))
  have e : m*(m-1)*(m-2).factorial = m.factorial := by
    obtain ⟨j,rfl⟩ : ∃ j, m=j+2 := ⟨m-2,by omega⟩
    rw [factorial_succ (j+1),factorial_succ j,mul_assoc]
    rfl
  rw [e,mul_assoc] at z
  have := der_bounds (show 3 ≤ m by omega)
  omega

theorem no_der_ratio {b : ℕ} (t : Strong T) (hb : 0 < b) (h : UnaryPair a b)
    (e : D m = T*b) : False := by
  have hn := t.pos
  have nz : D m ≠ 0 := by rw [e]; positivity
  obtain ⟨hm,g⟩ := t.input nz (by rw [e,padicValNat.mul hn.ne' hb.ne']; omega)
  have f := skip hm g
  have d := der_bounds (show 3 ≤ m by omega)
  have lo : m-2 < a := by
    by_contra! hl
    have le : b ≤ a.factorial := by
      rcases h with rfl|rfl
      · exact le_rfl
      · by_cases ha : 3 ≤ a
        · have := der_bounds ha; omega
        · interval_cases a <;> decide
    exact f.not_ge (e.le.trans (Nat.mul_le_mul_left _ (le.trans (Nat.factorial_le hl))))
  have up : a < m := by
    by_contra! hl
    have := Nat.factorial_le hl
    have := (h.bounds (by omega)).1
    have := Nat.mul_lt_mul_of_pos_right (by have := t.big; omega : 3 < T) hb
    omega
  obtain ⟨i,rfl⟩ : ∃ i, m=i+3 := ⟨m-3,by omega⟩
  obtain rfl : a = i+2 := by omega
  have dv : i+1 ∣ b := by
    rcases h with rfl|rfl
    · exact Nat.dvd_factorial (by omega) (by omega)
    rw [numDerangements_add_two]; exact dvd_mul_right _ _
  have p := dvd_mul_of_dvd_right dv T
  rw [← e] at p
  have ev : 2 ∣ D (i+3) := by
    rw [e]
    exact dvd_mul_of_dvd_left (padicValNat.dvd_of_ne_zero (show padicValNat 2 T ≠ 0 from
      (show 0 < padicValNat 2 T from t.two).ne')) _
  have f := Cancel.der_odd (show (i+3)%2 = 1 by have := Cancel.derParity (i+3); omega)
  change D (i+3)+1 = (i+3)*D (i+2) at f
  have v : i+1 ∣ D (i+3)+1 := by
    rw [f,numDerangements_add_two i]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right p).mp v)
  omega

theorem no_reverse_fact (t : Strong T) (e : a.factorial = T * D m) : False := by
  have hm : D m ≠ 0 := by intro z; rw [z,mul_zero] at e; exact Nat.factorial_ne_zero _ e
  have lo := t.low
  have hi := t.high
  have f := Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 59) a
  rw [Nat.factorization_def _ (by decide : Nat.Prime 59),e,padicValNat.mul t.pos.ne' hm] at f
  have big := Cancel.fact2 a
  rw [e,padicValNat.mul t.pos.ne' hm] at big
  by_cases sm : m < 6
  · have u : padicValNat 2 (D m) ≤ 5 := by interval_cases m <;> decide +kernel
    omega
  have sub := Cancel.der_low (show 6 ≤ m by omega)
  have le : m ≤ a := by
    by_contra! h
    have hi := (Nat.factorial_le (show a+1 ≤ m by omega)).trans (der_bounds (by omega : 3 ≤ m)).1
    rw [Nat.factorial_succ] at hi
    have g : D m ≤ a.factorial := by rw [e]; exact Nat.le_mul_of_pos_left _ t.pos
    have := Nat.mul_lt_mul_of_pos_right (show 3 < a+1 by omega) (Nat.factorial_pos a)
    omega
  omega

end ThreeFours.QDomain.Der

/-! Separating the inner operations in the additive case. -/
namespace ThreeFours.QDomain
namespace Sieve
open Checks
variable {x y u : ℚ}

theorem Mark.sum (wx : Atom x) (wy : Atom y) : Mark (x+y) false := by
  obtain ⟨a,ma,ha⟩ := digit wx
  obtain ⟨b,mb,hb⟩ := digit wy
  obtain ⟨p,q,_⟩ := right _ ma _ mb
  rw [sub_eq_add_neg] at q
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> refine ⟨_,ha.add hb,?_⟩
  · exact p
  · exact q
  · rw [show -(a:R)+b = -((a:R)+ -b) by ring,side_neg,q]
  · rw [← neg_add,side_neg,p]

theorem Mark.mul (wx : Atom x) (wy : Atom y) : Mark (x*y) false := by
  obtain ⟨a,ma,ha⟩ := digit wx
  obtain ⟨b,mb,hb⟩ := digit wy
  have p := (right _ ma _ mb).2.2
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    exact ⟨_,ha.mul hb,by simp only [neg_mul,mul_neg,side_neg,p]⟩

theorem Mark.fact (m : ℕ) : Mark m.factorial false := by
  refine ⟨_,Rep.nat _,?_⟩
  by_cases hm : m < 62
  · exact fact_right ⟨m,hm⟩
  have d : M ∣ m.factorial := dvd_trans (show M ∣ Nat.factorial 61 by decide)
    (Nat.factorial_dvd_factorial (by omega))
  rw [(ZMod.natCast_eq_natCast_iff _ _ M).mpr (Nat.modEq_zero_iff_dvd.mpr d)]
  decide +kernel

theorem Mark.lit (h : Literal 2 u) : Mark u false := by
  rcases lit_two h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,by simpa using Rep.nat (M:=M) 44,by decide +kernel⟩
  · exact ⟨(811598973790:ℕ),Rep.fraction 22 5 (by decide) (by decide) (by decide),by decide⟩
  · exact ⟨(81159897379:ℕ),Rep.fraction 11 25 (by decide) (by decide) (by decide),by decide⟩
  · exact ⟨(901776637544:ℕ),Rep.fraction 40 9 (by decide) (by decide) (by decide),by decide⟩
  · exact ⟨(901776637540:ℕ),Rep.fraction 4 9 (by decide) (by decide) (by decide),by decide⟩

end Sieve
end ThreeFours.QDomain

/-! ## The affine and multiplicative relations -/
namespace ThreeFours.QDomain.Table

def Digit (X : ℚ) : Prop := 0 ≤ X ∧ Atom X

def EitherSign (B X Y : ℚ) : Prop := B = |X+Y| ∨ B = |X-Y|

def Scale (T Z B : ℚ) : Prop := T = B*Z ∨ B = T*Z ∨ Z = T*B

/-- B is a rational power of X, expressed with integer powers only. -/
def Power (B X : ℚ) : Prop := ∃ (j : ℤ) (m : ℕ), 0 < m ∧ B^m = X^j

end ThreeFours.QDomain.Table

namespace ThreeFours.QDomain
theorem Table.EitherSign.cut {T Z B : ℚ} (sg : Table.EitherSign B T Z) (hz : Table.Digit Z) :
    ∃ z, Atom z ∧ |B| = |T+z| := by
  rcases sg with u|u
  · exact ⟨Z,hz.2,by rw [u,abs_abs]⟩
  exact ⟨-Z,hz.2.neg,by rw [u,abs_abs,sub_eq_add_neg]⟩

end ThreeFours.QDomain

/-! One joint projection for detecting high values in a ratio or a sum.
Scaling by 45 clears every possible one-digit denominator. -/
namespace ThreeFours.QDomain.Growth
open Nat Checks Depth Cancel
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
variable {X Y : ℚ} {n m : ℕ}

private def ps := [16,31,59,199]
private def c : Chart := ⟨ps,eval% edges ps,[],
    eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
private theorem cl : c.Closed := by decide +kernel

private theorem residue (h : Table.Digit X) (e : 45*X = n) :
    ∃ a ∈ c.mag, n ≡ 45*a [MOD c.M] := by
  obtain ⟨a,ma,ha⟩ := cl.digit h.2
  rw [abs_of_nonneg h.1] at ha
  have g := (Rep.nat 45).mul ha
  rw [show (↑(45:ℕ):ℚ)=45 by norm_num,e] at g
  exact ⟨a,ma,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    rw [Nat.cast_mul]; exact (Rep.nat _).unique g)⟩

private theorem cancel : ∀ a ∈ c.mag, ∀ b ∈ c.mag,
    16 ∣ 45*a+45*b → (199 ∣ 45*a+45*b ∨ 59 ∣ 45*a+45*b) → 199 ∣ 45*a := by
  decide +kernel

theorem val45 (q : ℕ) (h : q=2 ∨ q=59 ∨ q=199) :
    padicValRat q 45 = 0 := by rcases h with rfl|rfl|rfl <;> decide +kernel

theorem scaled_val {n : ℕ} (h : 45*X = n) (nx : 0 < X)
    {q : ℕ} [Fact q.Prime] (hq : q=2 ∨ q=59 ∨ q=199) :
    padicValRat q X = padicValNat q n := by
  have t := congrArg (padicValRat q) h
  rwa [padicValRat.mul (by decide) nx.ne',val45 _ hq,zero_add,padicValRat.of_nat] at t

private theorem large_of_dvd (e : 45*X = n) (nx : 0 < X) (d : 199 ∣ n) : 0 < p X := by
  have nz : n ≠ 0 := by intro h; rw [h,Nat.cast_zero] at e; linarith
  unfold p
  rw [scaled_val e nx (.inr (.inr rfl))]
  have := (dvd_iff_padicValNat_ne_zero nz).mp d
  omega

theorem high (hy : Table.Digit Y) (ny : 0 < Y) (h : Rep Y (0:ZMod 31)) : 0 < p Y := by
  obtain ⟨_,u⟩ := entry_of_write hy.2.real ny
  obtain ⟨m,e⟩ := u.scaled
  obtain ⟨a,ma,ha⟩ := cl.digit hy.2
  rw [abs_of_pos ny] at ha
  have zero := (ha.project (by decide : 31 ∣ c.M)).unique h
  have step : ∀ a ∈ c.mag, (a:ZMod 31) = 0 → (a:ZMod 199) = 0 := by decide +kernel
  have v := ha.project (by decide : 199 ∣ c.M)
  rw [step a ma zero] at v
  have g := (Rep.nat 45).mul v
  rw [show (↑(45:ℕ):ℚ)=45 by norm_num,e,mul_zero] at g
  exact large_of_dvd e ny ((ZMod.natCast_eq_zero_iff _ _).mp ((Rep.nat _).unique g))

theorem cancel_high (hx : Table.Digit X) (hy : Table.Digit Y)
    (ex : 45*X=n) (ey : 45*Y=m) (nx : 0 < X)
    (bits : 16 ∣ n+m) (u : 199 ∣ n+m ∨ 59 ∣ n+m) : 0 < p X := by
  obtain ⟨a,ma,ha⟩ := residue hx ex
  obtain ⟨b,mb,hb⟩ := residue hy ey
  have h := ha.add hb
  apply large_of_dvd ex nx
  rw [ha.dvd_iff (by decide : 199 ∣ c.M)]
  exact cancel a ma b mb ((h.dvd_iff (by decide : 16 ∣ c.M)).mp bits)
    (u.imp (h.dvd_iff (by decide : 199 ∣ c.M)).mp (h.dvd_iff (by decide : 59 ∣ c.M)).mp)

end ThreeFours.QDomain.Growth

namespace ThreeFours.QDomain.HSet
open Checks Depth
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
def ps := [2,11,13,131]
def atlas : Chart := ⟨ps,eval% edges ps,eval% Depth.targets ps,
    eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : atlas.Good := by decide +kernel
abbrev M := atlas.M
abbrev mag := atlas.mag
abbrev V := ZMod M
abbrev ts := atlas.ts

end ThreeFours.QDomain.HSet

/-! Division of two high one-digit values. Removing the factorial
leaves a factor divisible by 11 after every nonempty pair of steps,
and in fixed subgroups at 13 and 131. -/
namespace ThreeFours.QDomain.HSet
open Nat Checks
open Cancel (hop hop_iter)

def Normal (c : ℕ) : Prop :=
  (c=1 ∨ (c:ZMod 11)=0) ∧ (c:ZMod 13)^4=1 ∧ (c:ZMod 131)^10=1

theorem advance {t : ℕ} (ht : 265 ≤ t) (div : M ∣ t) :
    ∃ c : ℕ, hop t = t*c ∧ (c:ZMod 11)=0 ∧ (c:ZMod 13)^4=1 ∧ (c:ZMod 131)^10=1 := by
  obtain ⟨c,h,_,v⟩ := Cancel.multiplier ht (dvd_trans (by decide : 2 ∣ M) div)
  refine ⟨c,h,?_⟩
  have get (q : ℕ) (hq : 0 < q) (d : 2*q ∣ M) := v q hq (dvd_trans d div)
  rw [get 11 (by decide) (by decide),get 13 (by decide) (by decide),
    get 131 (by decide) (by decide)]
  decide +kernel

theorem factor {t : ℕ} (ht : 265 ≤ t) (dv : M ∣ t) (k : ℕ) :
    ∃ c : ℕ, (hop^[k]) t = t*c ∧ Normal c := by
  induction k with
  | zero => exact ⟨1,by simp,by simp [Normal]⟩
  | succ k ih =>
    obtain ⟨c,e,_,a,b⟩ := ih
    have big := (hop_iter ht (dvd_trans (by decide : 2 ∣ M) dv) k).1
    obtain ⟨u,f,g,h,i⟩ := advance big (by rw [e]; exact dvd_mul_of_dvd_left dv _)
    refine ⟨c*u,?_,?_⟩
    · rw [Function.iterate_succ_apply',f,e,mul_assoc]
    · simp [Normal,Nat.cast_mul,g,mul_pow,a,b,h,i]

theorem normal {X : ℚ} (hx : Table.Digit X) (hp : 0 < p X) :
    ∃ b c : ℕ, Writes 1 b ∧ 265 ≤ b ∧ p X = f199 b ∧
      X = (hop^[c]) b.factorial := by
  have f := magnitude hx.2
  rw [abs_of_nonneg hx.1] at f
  rcases f with ⟨n,w,rfl⟩|rfl|rfl|rfl
  · unfold p at *
    rw [padicValRat.of_nat,← Nat.factorization_def _ (by norm_num : Nat.Prime 199)] at hp ⊢
    obtain ⟨b,c,a,h,d,_,e⟩ := Cancel.orbit w (.inl (by omega))
    exact ⟨b,c,a,h,by exact_mod_cast d,by exact_mod_cast e⟩
  all_goals exact (False.elim ((by decide +kernel : ¬ _) hp))

theorem same_orbit {X Y : ℚ} (hx : Table.Digit X) (hy : Table.Digit Y)
    (py : 0 < p Y) (pe : p X = p Y) :
    ∃ a i j : ℕ, 265 ≤ a ∧ X = (hop^[i]) a.factorial ∧ Y = (hop^[j]) a.factorial := by
  obtain ⟨a,i,wa,ha,pa,eq⟩ := normal hx (pe.symm ▸ py)
  obtain ⟨d,j,wd,hd,pd,er⟩ := normal hy py
  obtain rfl : a=d := by
    rcases lt_trichotomy a d with l|l|l
    · have := seed_gap wa wd ha l; omega
    · exact l
    · have := seed_gap wd wa hd l; omega
  exact ⟨a,i,j,ha,eq,er⟩

private def f11 := ZMod.castHom (by decide : 11 ∣ M) (ZMod 11)
private def f13 := ZMod.castHom (by decide : 13 ∣ M) (ZMod 13)
private def f131 := ZMod.castHom (by decide : 131 ∣ M) (ZMod 131)

private def Pass (b : V) : Prop :=
  b ≠ 1 ∧ b ≠ -1 ∧ (f11 b = 0 → f13 b ^ 4 = 1 → f131 b ^ 10 = 1 → False)

private instance : DecidablePred Pass := fun b => by unfold Pass; infer_instance

private theorem flip {b : V} (h : Pass b) : Pass (-b) := by
  refine ⟨by simpa [neg_eq_iff_eq_neg] using h.2.1,by simpa using h.1,?_⟩
  simp only [map_neg,neg_eq_zero,(by decide : Even 4).neg_pow,(by decide : Even 10).neg_pow]
  exact h.2.2

private theorem check : ∀ t ∈ ts, ∀ z ∈ mag,
    Depth.Fibre Pass ((t:V)+z) ∧ Depth.Fibre Pass ((t:V)-z) := by
  iterate 4 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

private theorem reject {U : ℚ} {b : V} {c : ℕ} (h : Pass b) (hb : Rep U b)
    (nc : Normal c) (eq : U = c ∨ U*c = 1) : False := by
  obtain ⟨one|zero,u,v⟩ := nc
  · have e : U = 1 := by simpa [one] using eq
    rw [e] at hb
    exact h.1 (hb.unique (by simpa using (Rep.nat (M:=M) 1)))
  rcases eq with e|e
  · rw [e] at hb
    have f := hb.unique (Rep.nat _)
    apply h.2.2
    · rw [f,map_natCast,zero]
    · rwa [f,map_natCast]
    · rwa [f,map_natCast]
  · have p := hb.mul (Rep.nat c)
    rw [e] at p
    have f := congrArg f11 (p.unique (by simpa using (Rep.nat (M:=M) 1) : Rep 1 (1:V)))
    rw [map_mul,map_natCast,zero,mul_zero,map_one] at f
    exact (by decide : (0:ZMod 11) ≠ 1) f

private theorem compare {a i j : ℕ} (ha : 265 ≤ a) (le : i ≤ j) :
    ∃ c : ℕ, (hop^[j]) a.factorial = (hop^[i]) a.factorial * c ∧ Normal c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have n : 265 ≤ a.factorial := ha.trans (Nat.self_le_factorial _)
  have dvd := dvd_trans (by decide +kernel : M ∣ (265:ℕ).factorial) (Nat.factorial_dvd_factorial ha)
  obtain ⟨c,e,_⟩ := factor n dvd i
  rw [add_comm,Function.iterate_add_apply]
  exact factor (hop_iter n (dvd_trans (by decide : 2 ∣ M) dvd) i).1
    (by rw [e]; exact dvd_mul_of_dvd_left dvd _) _

theorem same {L k s : ℕ} {Z B X Y : ℚ} (hl : 9 ≤ L) (hz : Table.Digit Z) (hb : 0 < B)
    (sg : Table.EitherSign B ((Family.N L:ℚ)^(2^k:ℕ)) Z)
    (hx : Table.Digit X) (hy : Table.Digit Y) (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y)
    (py : 0 < p Y) (pe : p X = p Y) : False := by
  obtain ⟨z,wz,cut⟩ := sg.cut hz
  obtain ⟨b,rep,hv⟩ := Depth.rectangle ok (test:=Pass) (fun _ => flip) check hl k s wz cut
  have rv := rep.pow (2^s:ℕ)
  obtain ⟨a,i,j,ha,eq,er⟩ := same_orbit hx hy py pe
  have nx := (div_pos_iff_of_pos_right ny).mp ((pow_pos hb (2^s:ℕ)).trans_eq e)
  rcases le_total j i with l|l
  · obtain ⟨c,f,g⟩ := compare ha l
    have F : X = Y*c := by rw [eq,er,f,Nat.cast_mul]
    exact reject hv rv g (.inl (by rw [e,F,mul_div_cancel_left₀ _ ny.ne']))
  · obtain ⟨c,f,g⟩ := compare ha l
    have F : Y = X*c := by rw [eq,er,f,Nat.cast_mul]
    exact reject hv rv g (.inr (by rw [e,div_mul_eq_mul_div,← F,div_self ny.ne']))

end ThreeFours.QDomain.HSet
