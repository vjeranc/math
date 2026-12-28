import Proofs.Expressions.Real.MinimumFor91.Residues

namespace ThreeFours.NinetyOne.Simple
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
open Residues
open QDomain.Sieve (reps)
def ps : List ℕ := [8, 7, 11, 13, 31, 41, 73, 61]
def atlas : Chart := ⟨ps,eval% edges ps,eval% targets91 ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : Valid atlas := by decide +kernel
abbrev M := atlas.M
abbrev V := ZMod M
abbrev mag := atlas.mag
abbrev ts := atlas.ts

def inverses : List Nat := eval% (mag.filter (fun y => y.gcd M == 1)).map fun y =>
  Depth.frac ps 1 y

def bases := mag ++ inverses
def bits : ℕ × ℕ × ℕ := eval% Depth.separate 27943 27239 29803 (Depth.points atlas)
  (((mag.flatMap fun a => mag.flatMap fun b => [a+b, a+M-b, a*b]) ++
    ((List.range 74).map Nat.factorial) ++
    twoDigitResidues ps ++
    (bases.flatMap fun x => reps.map fun n => ((x : ZMod M)^n).val)).map (Depth.key M))

def tag (x : ℕ) : Bool :=
  bits.1.testBit (x%27943) ^^ bits.2.1.testBit (x%27239) ^^ bits.2.2.testBit (x%29803)

def smallMask (p : ℕ) : ℕ := numeratorMask M bases p

def smallTag (n : ℕ) : Bool :=
  (eval% smallMask 8137).testBit (n%8137) && (eval% smallMask 8191).testBit (n%8191) &&
  (eval% smallMask 8209).testBit (n%8209) && (eval% smallMask 8231).testBit (n%8231) &&
  (eval% smallMask 8233).testBit (n%8233)

abbrev R := ZMod M

def small (x : R) : Bool := smallTag (min x.val (-x).val)

def side (x : R) : Bool := rootFilter tag small x

@[simp] theorem side_neg (x : R) : side (-x) = side x :=
  rootFilter_neg tag smallTag x

set_option maxRecDepth 8192
set_option maxHeartbeats 200000000

theorem right : ∀ a ∈ mag, ∀ b ∈ mag,
    side ((a:R)+b) = false ∧ side ((a:R)-b) = false ∧ side ((a:R)*b) = false := by
  decide +kernel

theorem units : ∀ a ∈ mag, Nat.Coprime a M → ∃ d ∈ inverses, (a:R)*d = 1 := by
  decide +kernel

theorem fact_right : ∀ a : Fin 74, side ((a.val.factorial : ℕ):R) = false := by
  decide +kernel

def Pass (x : R) : Prop := side x = true
instance : DecidablePred Pass := fun x => by unfold Pass; infer_instance

-- Check one target residue per kernel call so the reductions for all
-- fourteen rows do not have to be kept in memory at the same time.
private abbrev TargetRow (t : ℕ) : Prop :=
  ∀ z ∈ atlas.mag, Fibre Pass ((t:R)+z) ∧ Fibre Pass ((t:R)-z)

theorem left : ∀ t ∈ atlas.ts, ∀ z ∈ atlas.mag,
    Fibre Pass ((t:R)+z) ∧ Fibre Pass ((t:R)-z) := by
  change ∀ t ∈ atlas.ts, TargetRow t
  simp only [atlas, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

variable {x y : ℚ}
theorem unsigned (w : Atom x) : ∃ t ∈ mag, Rep |x| (t:R) := ok.1.digit w

theorem digit (w : Atom x) : ∃ t ∈ mag, Rep x (t:R) ∨ Rep x (- (t:R)) :=
  ok.1.signed w

def Mark (x : ℚ) (c : Bool) : Prop := Marked side x c

theorem Mark.conflict (h : Mark x true) (g : Mark x false) : False :=
  Marked.conflict h g

theorem Mark.of_abs {c : Bool} (h : Mark x c) (e : |y| = |x|) : Mark y c :=
  Marked.of_abs side_neg h e

theorem Mark.outer {s : ℕ} {u : ℚ} (w : Atom x)
    (g : Outer 91 (x+y)) (e : |u| = |y|^(2^s : ℕ)) : Mark u true := by
  obtain ⟨k,h⟩ := g
  obtain ⟨z,wz,hz⟩ := translate_eq w h
  obtain ⟨b,hb,hp⟩ := square_grid ok (test := Pass)
    (by intro a; unfold Pass; rw [side_neg]; exact id) left k s wz hz
  exact Mark.of_abs (x := y^(2^s:ℕ)) ⟨_,hb.pow _,hp⟩ (by rw [e,abs_pow])

private theorem period : ∀ a ∈ bases, a^(2520+5)%M = a^5%M := by decide +kernel

theorem reduce_index {a n : ℕ} (ha : a ∈ bases) (w : Writes 1 n) :
    ∃ k ∈ reps, (a : ZMod M)^n = (a : ZMod M)^k :=
  QDomain.Sieve.reduce_period (period a ha) w

private theorem table : ∀ a ∈ bases, ∀ n ∈ reps, side ((↑(a^n:ℕ)):R) = false := by
  decide +kernel

private theorem fractions : ∀ a ∈ bases, small ((a:R)^2) = true ∧ small ((a:R)^4) = true := by
  decide +kernel

theorem Mark.power {x v u : ℚ} (h : Mark u true) (wx : Atom x) (wv : Atom v)
    (hx : 0 < x) (eq : u^v.den = x^v.num) : False := by
  obtain ⟨r,hr,tr⟩ := h
  exact ok.1.exclude_power (evaluate := fun a n => (a:R)^n) (label := side) (bit := false)
    units reduce_index (cast_power_table table) fractions
    hr (by simp [tr]) (rootFilter_pass tr).2 wx wv hx eq

variable {u : ℚ}
theorem Mark.sum (wx : Atom x) (wy : Atom y) : Mark (x+y) false :=
  ok.1.sum side_neg right wx wy

theorem Mark.mul (wx : Atom x) (wy : Atom y) : Mark (x*y) false :=
  ok.1.mul side_neg right wx wy

theorem Mark.fact (m : ℕ) : Mark m.factorial false :=
  Marked.factorial (by decide : M ∣ Nat.factorial 73) fact_right m

theorem Mark.lit (h : Literal 2 u) : Mark u false :=
  Marked.literal ps (by decide +kernel) h


end ThreeFours.NinetyOne.Simple
