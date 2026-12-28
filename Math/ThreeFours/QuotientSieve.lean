import Math.Shared.FiniteChecks
import Math.ThreeFours.Residues

/-! Division without inverting a nonunit. For y*c=g, the claimed equation
implies x*c=g*B^d in the composite residue ring. A single chart works for
91 and the gap family, including every inner and outer root depth. -/
set_option autoImplicit false

namespace ThreeFours.QDomain.QuotientSieve
open Checks Depth
set_option maxHeartbeats 250000000
set_option maxRecDepth 8192
def ps := [2,7,31,61,73,127,131,97]
def atlas : Chart := ⟨ps,eval% edges ps,eval% (Depth.targets ps ++ orbitOf 91 ps),
    eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : atlas.Good := by decide +kernel
abbrev M := atlas.M
abbrev mag := atlas.mag
abbrev V := ZMod M
abbrev ts := atlas.ts

theorem digit {x : ℚ} (h : Table.Digit x) : ∃ t ∈ mag, Rep x (t:V) := by
  simpa only [abs_of_nonneg h.1] using ok.1.digit h.2

/-- The two multipliers are 14 times 61 and 14 times 131.
Use the first whenever it clears the denominator and separates every
numerator from the target. Otherwise try the second. The kernel checks
both the resulting equations and the separation, independently of this search. -/
def gains : List ℕ := [854,1834]

private def multiplier (y g : ℕ) := Depth.crt ps fun p =>
  if y%p=0 then 1 else g*(((List.range p).find? fun i => y*i%p == 1).getD 0)

def cert : List (ℕ × ℕ × ℕ) := eval% Id.run do
  let targets := Std.HashSet.ofList ((Depth.points atlas 5).map fun x => Depth.key M (854*x))
  return (mag.filter (fun y => y%31 != 0)).map fun y =>
    let c := multiplier y 854
    if y*c%M == 854 && mag.all (fun x => !targets.contains (Depth.key M (c*x))) then
      (y,854,c)
    else (y,1834,multiplier y 1834)

def bits : ℕ × ℕ × ℕ := eval% Depth.separate 160001 166013 172001
  ((Depth.points atlas 5).flatMap fun x => gains.map fun g => M*g + Depth.key M (g*x))
  (cert.flatMap fun (_,g,b) => mag.map fun x => M*g + Depth.key M (b*x))

def tag (x : ℕ) : Bool :=
  bits.1.testBit (x%160001) ^^ bits.2.1.testBit (x%166013) ^^ bits.2.2.testBit (x%172001)

def side (g : ℕ) (x : V) : Bool :=
  tag (M*g + min x.val (-x).val)

theorem side_neg (g : ℕ) (x : V) : side g (-x) = side g x := by
  rw [side,neg_neg,min_comm,side]

theorem right : ∀ a ∈ cert, a.2.1 ∈ gains ∧ (a.1:V)*a.2.2 = a.2.1 ∧
    ∀ x ∈ mag, side a.2.1 ((x:V)*a.2.2) = false := by
  iterate 2 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

theorem cover : ∀ y ∈ mag, y%31 ≠ 0 → y ∈ cert.map Prod.fst := by decide +kernel

def Pass (b : V) : Prop := ∀ g ∈ gains, side g (b*(g:V)) = true
instance : DecidablePred Pass := fun b => by unfold Pass; infer_instance
abbrev Good := Depth.Window 5 Pass

theorem flip (b : V) (h : Pass b) : Pass (-b) := by
  intro g hg
  rw [neg_mul,side_neg]
  exact h _ hg

-- Check target residues separately to bound peak kernel memory.
set_option Elab.async false
theorem left : ∀ t ∈ ts, ∀ a ∈ mag, Good ((t:V)+a) ∧ Good ((t:V)-a) := by
  iterate 5 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

theorem vanishes {s : ℕ} {T Z B X Y : ℚ}
    (target : ∃ t ∈ ts, Rep T (t:V)) (hz : Atom Z) (cut : |B| = |T + Z|)
    (hx : Table.Digit X) (hy : Table.Digit Y) (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y) :
    Rep Y (0:ZMod 31) := by
  obtain ⟨b,hb,h⟩ := Depth.rectangle ok.1 target (test:=Pass) flip left s hz cut
  obtain ⟨x,mx,rx⟩ := digit hx
  obtain ⟨y,my,ry⟩ := digit hy
  by_cases zero : y%31 = 0
  · have f := ry.project (by decide : 31 ∣ M)
    rwa [(ZMod.natCast_eq_zero_iff y 31).mpr (Nat.dvd_of_mod_eq_zero zero)] at f
  obtain ⟨⟨u,g,c⟩,mc,rfl⟩ := List.mem_map.mp (cover y my zero)
  have ⟨hg,eq,ng⟩ := right _ mc
  change (u:V)*c = g at eq
  have hh : side g ((x:V)*c) = false := ng _ mx
  have aux {a : V} (ha : Rep B a) : (x:V)*c = a^(2^s:ℕ)*g := by
    have r := (ha.pow (2^s:ℕ)).mul ry
    rw [e,div_mul_cancel₀ _ ny.ne'] at r
    rw [rx.unique r,mul_assoc,eq]
  rw [aux hb,h g hg] at hh
  contradiction

end ThreeFours.QDomain.QuotientSieve
