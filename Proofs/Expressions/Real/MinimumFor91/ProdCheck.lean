import Proofs.Expressions.Real.MinimumFor91.Finite

namespace ThreeFours.NinetyOne.Low
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

set_option Elab.async false
abbrev R := ZMod M
def tries := (ts.flatMap (fun t => candidates t (zs ++ zi))) ++
  (ti.flatMap fun t => candidates t zs)
def bits : ℕ × ℕ × ℕ := eval% Depth.separate 125003 127363 129707 (tries.map (Depth.key M))
  (((mag.flatMap fun a => mag.flatMap fun b => [a+b, a+M-b, a*b]) ++
    ((List.range 132).map Nat.factorial) ++
    [44,5846279412934,6430907354223,1623966503596,1623966503592] ++
    (bases.flatMap fun x => reps.map fun n => (fast x 17 n).val)).map (Depth.key M))

def tag (x : ℕ) : Bool :=
  bits.1.testBit (x%125003) ^^ bits.2.1.testBit (x%127363) ^^ bits.2.2.testBit (x%129707)

def smallMask (p : ℕ) : ℕ :=
  (bases.flatMap fun a => [a^2,a^4]).foldl (fun m x => m ||| (1 <<< (Depth.key M x % p))) 0

def smallTag (n : ℕ) : Bool :=
  (eval% smallMask 17011).testBit (n%17011) && (eval% smallMask 17021).testBit (n%17021) &&
  (eval% smallMask 17027).testBit (n%17027) && (eval% smallMask 17029).testBit (n%17029) &&
  (eval% smallMask 17033).testBit (n%17033)

def small (x : R) : Bool := smallTag (min x.val (-x).val)

def side (x : R) : Bool :=
  tag (min x.val (-x).val) && !small (x^3) && !small (x^5) && !small (x^9)

@[simp] theorem side_neg (x : R) : side (-x) = side x := by
  have f (m : ℕ) (hm : Odd m) : small ((-x)^m) = small (x^m) := by
    rw [hm.neg_pow]; simp only [small,neg_neg,min_comm]
  rw [side,neg_neg,min_comm (-x).val,f 3 (by decide),f 5 (by decide),f 9 (by decide)]
  rfl

def Pass (x : V) : Prop := side x = true
instance : DecidablePred Pass := fun x => by unfold Pass; infer_instance

def posCase (t : ℕ) := ∀ z ∈ zs ++ zi, Word Pass t z
instance (t : ℕ) : Decidable (posCase t) := by unfold posCase; infer_instance

theorem posCase_all : ∀ t ∈ ts, posCase t := by
  simp only [ts, c, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

def negCase (t : ℕ) := ∀ z ∈ zs, Word Pass t z
instance (t : ℕ) : Decidable (negCase t) := by unfold negCase; infer_instance

theorem negCase_all : ∀ t ∈ ti, negCase t := by
  simp only [ti, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem pass {Z U : ℚ} (w : Digit Z) (l : p Z ≤ 0) (e : Rescaled Z U)
    {u : V} (hu : Rep U u) : side u = true := by
  obtain ⟨t,mt,z,mz,s,rfl,f⟩ := rescaled w l e hu
  rcases List.mem_append.mp mt with h|h
  · exact (posCase_all _ h z mz).all mz s
  by_cases a : t ∈ ts
  · exact (posCase_all _ a z mz).all mz s
  exact (negCase_all _ h z (f.resolve_left a)).all mz s

end ThreeFours.NinetyOne.Low
