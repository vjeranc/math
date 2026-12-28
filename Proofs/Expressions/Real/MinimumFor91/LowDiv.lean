import Math.Shared.FiniteChecks
import Proofs.Expressions.Real.MinimumFor91.Finite

namespace ThreeFours.NinetyOne.Low.Division
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

set_option Elab.async false
-- Multipliers are verified for every denominator. Nonunits require
-- clearing some components before the remaining ones can be used.
def cert : List (ℕ × ℕ × ℕ) := eval% zs.map fun y =>
  let a := Nat.gcd y M
  let g := if a ∈ [5246,122,86] then 5246 else if a ∈ [74,1] then 74 else 262
  (y,g,Depth.crt ps fun p =>
    if y%p=0 then 1 else g*(((List.range p).find? fun i => y*i%p == 1).getD 0))

def gains : List ℕ := [5246,262,74]
def tries := ((ts ++ ti).flatMap (fun t => candidates t zs))

def bits : ℕ × ℕ × ℕ := eval% Depth.separate 163003 165367 167711
  (tries.flatMap fun x => gains.map fun g => M*g + g*x%M)
  (cert.flatMap fun (_,g,b) => mag.map fun x => M*g + b*x%M)

def tag (x : ℕ) : Bool :=
  bits.1.testBit (x%163003) ^^ bits.2.1.testBit (x%165367) ^^ bits.2.2.testBit (x%167711)

def side (g : ℕ) (x : V) : Bool := tag (M*g + x.val)
theorem right : ∀ a ∈ cert, a.2.1 ∈ gains ∧ (a.1:V)*a.2.2 = a.2.1 ∧
    ∀ x ∈ mag, side a.2.1 ((x:V)*a.2.2) = false := by
  iterate 2 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

theorem cover : ∀ y ∈ mag, y%31 ≠ 0 → y ∈ cert.map Prod.fst := by decide +kernel

def Pass (b : V) : Prop := ∀ g ∈ gains, side g (b*(g:V)) = true
instance : DecidablePred Pass := fun b => by unfold Pass; infer_instance

def test (t : ℕ) := ∀ z ∈ zs, Word Pass t z
instance (t : ℕ) : Decidable (test t) := by unfold test; infer_instance

theorem test_all : ∀ t ∈ ts ++ ti, test t := by
  simp only [ts, ti, c, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem large {Z X Y : ℚ} (w : Digit Z) (l : p Z ≤ 0) (hx : Digit X) (hy : Digit Y)
    (e : Stretch Z (X/Y)) : 0 < p Y := by
  obtain ⟨t,mt,z,mz,s,h⟩ := stretch w l e
  have check := (test_all t mt z mz).all (List.mem_append_left zi mz) s
  obtain ⟨x,mx,rx⟩ := digit ⟨hx.1.le,hx.2⟩
  obtain ⟨y,my,ry⟩ := digit ⟨hy.1.le,hy.2⟩
  by_cases zero : y%31 = 0
  · have f := ry.project (by decide : 31 ∣ M)
    rw [(ZMod.natCast_eq_zero_iff y 31).mpr (Nat.dvd_of_mod_eq_zero zero)] at f
    exact Growth.high ⟨hy.1.le,hy.2⟩ hy.1 f
  obtain ⟨⟨u,g,a⟩,mc,rfl⟩ := List.mem_map.mp (cover y my zero)
  have ⟨hg,eq,ng⟩ := right _ mc
  change (u:V)*a = g at eq
  have hh : side g ((x:V)*a) = false := ng _ mx
  have r := h.mul ry
  rw [div_mul_cancel₀ _ hy.1.ne'] at r
  rw [rx.unique r,mul_assoc,eq,check g hg] at hh
  contradiction

end ThreeFours.NinetyOne.Low.Division
