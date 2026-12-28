import Math.ThreeFours.Family

set_option autoImplicit false

/-! ## Rational residues, one-digit charts and repeated squaring -/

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

def orbitOf (n : ℕ) (ps : List ℕ) : List ℕ :=
  close (fun x => x*x%ps.prod) 128 [n]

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

/-- The integer part of a residue chart works even when fractions such as
2/5 cannot be represented modulo the period used for exponents. -/
theorem natural (co : c.parts.Pairwise Coprime) (f : c.M ∣ (265:ℕ).factorial)
    (pr : ∀ q ∈ c.parts, 0 < period q ∧ Even (period q) ∧ q ∣ period q ∧ period q ∣ c.M)
    (init : ∀ n ∈ seeds, n%c.M ∈ c.ns)
    (step : ∀ t ∈ c.states, t.2 ∈ c.ns ∧ ∀ q ∈ c.parts, advance q t.1 = t.2%q)
    {n : ℕ} (w : Writes 1 n) : ∃ t ∈ c.ns, n ≡ t [MOD c.M] := by
  refine Checks.natural f init ?_ w
  intro a ha b hb
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hz',eq⟩ := step z hz
  refine ⟨z.2,hz',(modEq_list_prod_iff co).mpr fun i => ?_⟩
  have l := c.parts.get_mem i
  obtain ⟨pos,ev,d,d'⟩ := pr _ l
  exact Checks.project hb d d' pos ev (eq _ l)

variable {c}
theorem Closed.digit (ok : c.Closed) {x : ℚ} (w : Atom x) :
    ∃ r ∈ c.mag, Rep |x| (r:ZMod c.M) := by
  obtain ⟨co,f,pr,init,step,cp,cn,ct,u,v,t⟩ := ok
  rcases magnitude w with ⟨n,g,e⟩|e|e|e
  · obtain ⟨a,ma,ha⟩ := c.natural co f pr init step g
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
def Window {M : ℕ} (start : ℕ) (test : ZMod M → Prop) (x : ZMod M) : Prop :=
  sqIter x (start + 12) = sqIter x start ∧ ∀ i : Fin (start + 12), test (sqIter x i.val)

instance {M : ℕ} (start : ℕ) (test : ZMod M → Prop) [DecidablePred test] (x : ZMod M) :
    Decidable (Window start test x) := by unfold Window; infer_instance

abbrev Fibre {M : ℕ} := @Window M 3

/-- A single repeat in the squaring orbit suffices to check a predicate
at every depth. The preperiod and period may vary between certificates. -/
theorem sqIter_all {M start stop : ℕ} {test : ZMod M → Prop} {x : ZMod M}
    (lt : start < stop) (wrap : sqIter x stop = sqIter x start)
    (checked : ∀ i : Fin stop, test (sqIter x i.val)) (s : ℕ) : test (x^(2^s : ℕ)) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s < stop
    · rw [← sqIter_eq]; exact checked ⟨s,hs⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hs)
    rw [sqIter_eq,sqIter_eq] at wrap
    rw [pow_add,pow_mul,wrap,← pow_mul,← pow_add]
    exact ih _ (by omega)

theorem Window.all {M start : ℕ} {test : ZMod M → Prop} {x : ZMod M}
    (h : Window start test x) (s : ℕ) : test (x^(2^s : ℕ)) :=
  sqIter_all (by omega : start < start + 12) h.1 h.2 s

theorem Fibre.all {M : ℕ} {test : ZMod M → Prop} {x : ZMod M}
    (h : Fibre test x) (s : ℕ) : test (x^(2^s : ℕ)) :=
  Window.all h s

/-- Move a signed one-four operand across the equality. Reversing the
orientation of the whole sum changes only the sign of that operand. -/
theorem move_atom {x y T : ℚ} (w : Atom x) (h : |x+y| = T) :
    ∃ z, Atom z ∧ |y| = |T + z| := by
  rcases abs_choice (x+y) with f|f
  · exact ⟨-x,w.neg,by rw [← h,f]; ring_nf⟩
  · exact ⟨x,w,by rw [← h,f]; ring_nf; simp⟩

/-- A translated target has one of the tested residues, up to sign. -/
theorem translated {c : Chart} (ok : c.Closed) {T : ℚ}
    (target : ∃ t ∈ c.ts, Rep T (t:ZMod c.M)) {test : ZMod c.M → Prop}
    (cover : ∀ t ∈ c.ts, ∀ z ∈ c.mag, test ((t:ZMod c.M)+z) ∧ test ((t:ZMod c.M)-z))
    {Z B : ℚ} (hz : Atom Z)
    (cut : |B| = |T + Z|) :
    ∃ b, test b ∧ (Rep B b ∨ Rep B (-b)) := by
  obtain ⟨t,mt,ht⟩ := target
  obtain ⟨z,mz,hz'⟩ := ok.digit hz
  obtain ⟨a,ha,e⟩ : ∃ a : ZMod c.M, Rep (T + Z) a ∧ test a := by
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

theorem rectangle {start : ℕ} {c : Chart} (ok : c.Closed) {T : ℚ}
    (target : ∃ t ∈ c.ts, Rep T (t:ZMod c.M)) {test : ZMod c.M → Prop}
    (flip : ∀ a, test a → test (-a))
    (cover : ∀ t ∈ c.ts, ∀ z ∈ c.mag,
      Window start test ((t:ZMod c.M)+z) ∧ Window start test ((t:ZMod c.M)-z))
    (s : ℕ) {Z B : ℚ} (hz : Atom Z)
    (cut : |B| = |T + Z|) :
    ∃ b, Rep B b ∧ test (b^(2^s:ℕ)) := by
  obtain ⟨a,e,ha|ha⟩ := translated ok target (test:=Window start test) cover hz cut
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

def points (c : Chart) (start : ℕ := 3) : List ℕ :=
  c.ts.flatMap fun t => c.mag.flatMap fun z =>
    [t+z,t+c.M-z].flatMap fun b => (List.range (start + 12)).map fun i =>
      key c.M (sqIter (b:ZMod c.M) i).val

end ThreeFours.QDomain.Depth
