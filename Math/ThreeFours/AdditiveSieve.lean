import Math.Shared.FiniteChecks
import Math.ThreeFours.ResidueSieve
import Math.ThreeFours.SquaringOrbits

set_option autoImplicit false

/-! ## Residues for the additive cases -/

namespace ThreeFours.QDomain.Sieve

open Checks Depth
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
/-- A common projection for 91 and every target in the gap family.
The first orbit supplies the family seed required by Chart.Good. -/
def ps := [4,11,13,19,31,37,43,61]
def atlas : Chart := ⟨ps,eval% edges ps,eval% (Depth.targets ps ++ orbitOf 91 ps),
    eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : atlas.Good := by decide +kernel
abbrev M := atlas.M
abbrev mag := atlas.mag

def inverses : List Nat := eval% (mag.filter (fun y => y.gcd M == 1)).map fun y =>
  Depth.frac ps 1 y

def bases := mag ++ inverses
def bits : ℕ × ℕ × ℕ := eval% Depth.separate 40009 40013 40031 (prefixKeys atlas 2)
  ((pairKeys M mag ++
    ((List.range 62).map Nat.factorial) ++
    twoDigitResidues ps ++
    (bases.flatMap fun x => reps.map fun n => ((x : ZMod M)^n).val)).flatMap (backwardKeys M))

def tag (x : ℕ) : Bool :=
  bits.1.testBit (x%40009) ^^ bits.2.1.testBit (x%40013) ^^ bits.2.2.testBit (x%40031)

abbrev R := ZMod M

/-- A fractional-power hit must keep hitting the numerator set carried
forward by the same number of squarings. -/
def fractionsAtDepth := bases.flatMap fun x => [2,4].flatMap fun e =>
  (List.range 12).map fun i => Depth.key M (sqIter ((x : R)^e) i).val

def smallMask (p : ℕ) : ℕ :=
  fractionsAtDepth.foldl (fun m x => m ||| (1 <<< (x%p))) 0

def smallTag (n : ℕ) : Bool :=
  (eval% smallMask 50021).testBit (n%50021) && (eval% smallMask 50023).testBit (n%50023) &&
  (eval% smallMask 50033).testBit (n%50033) && (eval% smallMask 50047).testBit (n%50047)

def small (x : R) : Bool := smallTag (min x.val (-x).val)
def smallOrbit (x : R) := decide (∀ i : Fin 12, small (sqIter x i.val) = true)

def entry := rootFilter tag small
def side := backward entry

@[simp] theorem side_neg (x : R) : side (-x) = side x :=
  backward_neg _ (rootFilter_neg tag smallTag) x

set_option maxRecDepth 8192
set_option maxHeartbeats 150000000

theorem right : ∀ a ∈ mag, ∀ b ∈ mag,
    side ((a:R)+b) = false ∧ side ((a:R)-b) = false ∧ side ((a:R)*b) = false := by
  apply unordered_pairs side_neg
  decide +kernel

theorem units : ∀ a ∈ mag, Nat.Coprime a M → ∃ d ∈ inverses, (a:R)*d = 1 := by
  decide +kernel

theorem fact_right : ∀ a : Fin 62, side ((a.val.factorial : ℕ):R) = false := by
  decide +kernel

private theorem wrap : Wrap M 2 12 := by
  change Wrap ps.prod 2 12
  exact (wrap_parts_iff (by decide) (by decide) (by decide)).mpr (by decide +kernel)

def Pass (x : R) : Prop := ∀ i : Fin 3, entry (sqIter x i.val) = true
instance : DecidablePred Pass := fun x => by unfold Pass; infer_instance

theorem left : ∀ t ∈ atlas.ts, ∀ z ∈ atlas.mag,
    Pass ((t:R)+z) ∧ Pass ((t:R)-z) := by
  iterate 5 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

variable {x y u : ℚ}
theorem unsigned (w : Atom x) : ∃ t ∈ mag, Rep |x| (t:R) := ok.1.digit w

theorem digit (w : Atom x) : ∃ t ∈ mag, Rep x (t:R) ∨ Rep x (- (t:R)) :=
  ok.1.signed w

def Mark (x : ℚ) (c : Bool) : Prop := Marked side x c

theorem Mark.conflict (h : Mark x true) (g : Mark x false) : False :=
  Marked.conflict h g

theorem Mark.of_abs {c : Bool} (h : Mark x c) (e : |y| = |x|) : Mark y c :=
  Marked.of_abs side_neg h e

theorem Mark.outer {T : ℚ} {s : ℕ} {u : ℚ}
    (target : ∃ t ∈ atlas.ts, Rep T (t:R)) (w : Atom x)
    (cut : |y| = |T+x|) (e : |u| = |y|^(2^s : ℕ)) : Mark u true := by
  obtain ⟨b,hp,hb⟩ := translated ok.1 target (test := Pass) left w cut
  have lab : side (b^(2^s:ℕ)) = true := by
    rw [← sqIter_eq]
    exact backward_all entry (wrap b) hp s
  have m : Mark (y^(2^s:ℕ)) true := by
    rcases hb with hb|hb
    · exact ⟨_,hb.pow _,lab⟩
    refine ⟨_,hb.pow _,?_⟩
    rcases Nat.even_or_odd (2^s) with ev|od
    · rwa [ev.neg_pow]
    rwa [od.neg_pow,side_neg]
  exact Mark.of_abs m (by rw [e,abs_pow])

private theorem period : ∀ a ∈ bases, a^(2520+5)%M = a^5%M := by decide +kernel

theorem reduce_index {a n : ℕ} (ha : a ∈ bases) (w : Writes 1 n) :
    ∃ k ∈ reps, (a : ZMod M)^n = (a : ZMod M)^k :=
  QDomain.Sieve.reduce_period (period a ha) w

set_option maxHeartbeats 8000000

private theorem table : ∀ a ∈ bases, ∀ n ∈ reps, side ((↑(a^n:ℕ)):R) = false := by
  decide +kernel

private theorem fractions : ∀ a ∈ bases, smallOrbit ((a:R)^2) = true ∧ smallOrbit ((a:R)^4) = true := by
  decide +kernel

theorem Mark.power {x v u : ℚ} (h : Mark u true) (wx : Atom x) (wv : Atom v)
    (hx : 0 < x) (eq : u^v.den = x^v.num) : False := by
  obtain ⟨r,hr,tr⟩ := h
  obtain ⟨i,hi⟩ := backward_witness entry tr
  have miss (d : ℕ) (h : small ((sqIter r i.val)^d) = false) : smallOrbit (r^d) = false := by
    apply Bool.eq_false_iff.mpr
    intro w
    have same := of_decide_eq_true w i
    rw [sqIter_eq] at h same
    rw [← pow_mul,Nat.mul_comm,pow_mul,h] at same
    contradiction
  obtain ⟨h3,h5,h9⟩ := (rootFilter_pass hi).2
  exact ok.1.exclude_power (evaluate := fun a n => (a:R)^n) (label := side) (bit := false)
    units reduce_index (cast_power_table table) fractions
    hr (by simp [tr]) ⟨miss 3 h3,miss 5 h5,miss 9 h9⟩ wx wv hx eq

theorem Mark.sum (wx : Atom x) (wy : Atom y) : Mark (x+y) false :=
  ok.1.sum side_neg right wx wy

theorem Mark.mul (wx : Atom x) (wy : Atom y) : Mark (x*y) false :=
  ok.1.mul side_neg right wx wy

theorem Mark.fact (m : ℕ) : Mark m.factorial false :=
  Marked.factorial (by decide : M ∣ Nat.factorial 61) fact_right m

theorem Mark.lit (h : Literal 2 u) : Mark u false :=
  Marked.literal ps (by decide +kernel) h

/-- After translating the one-four operand, the entire inner squaring
orbit misses five of the seven constructors of Pair. Only these two
equations need further target-specific arguments. -/
theorem remaining {T : ℚ} {s : ℕ} (target : ∃ t ∈ atlas.ts, Rep T (t:R))
    (w : Atom x) (cut : |y| = |T+x|) (g : Pair u) (e : |u| = |y|^(2^s:ℕ)) :
    (∃ m : ℕ, |y|^(2^s:ℕ) = (numDerangements m:ℚ)) ∨
    (∃ a b : ℚ, Atom a ∧ Atom b ∧ b ≠ 0 ∧ |y|^(2^s:ℕ) = |a| / |b|) := by
  have mark := Mark.outer target w cut e
  cases g with
  | lit a => exact (mark.conflict (.lit a)).elim
  | fact m => exact (mark.conflict (.fact m)).elim
  | sum a b => exact (mark.conflict (.sum a b)).elim
  | mul a b => exact (mark.conflict (.mul a b)).elim
  | pow a b p _ eq => exact (mark.power a b p eq).elim
  | der m => exact .inl ⟨m,by rw [← e,Nat.abs_cast]⟩
  | div a b nb => exact .inr ⟨_,_,a,b,nb,by rw [← e,abs_div]⟩

end ThreeFours.QDomain.Sieve
