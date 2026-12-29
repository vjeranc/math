import Math.Shared.FiniteChecks
import Math.ThreeFours.Residues
import Math.ThreeFours.SquaringOrbits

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

/-- The projections kill precisely the coordinates dividing 14·61
or 14·131. Each is idempotent, so it commutes with squaring. -/
def projectAway (g : ℕ) := Depth.crt ps fun p => if g%p = 0 then 0 else 1

def gains : List ℕ := eval% [projectAway 854, projectAway 1834]

private theorem fixed : ∀ g ∈ gains, (g:V)*(g:V) = g := by decide +kernel

private theorem scale {g : ℕ} (hg : g ∈ gains) (x : V) (i : ℕ) :
    sqIter (x*g) i = sqIter x i * g := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sqIter, sqIter, ih, mul_mul_mul_comm, fixed _ hg]

private def multiplier (y g : ℕ) := Depth.crt ps fun p =>
  if y%p=0 then 1 else g*(((List.range p).find? fun i => y*i%p == 1).getD 0)

def cert : List (ℕ × ℕ × ℕ) := eval% Id.run do
  let first := projectAway 854
  let targets := Std.HashSet.ofList ((Depth.points atlas 5).map fun x => Depth.key M (first*x))
  return (mag.filter (fun y => y%31 != 0)).map fun y =>
    let c := multiplier y first
    if y*c%M == first && mag.all (fun x => !targets.contains (Depth.key M (c*x))) then
      (y,first,c)
    else (y,projectAway 1834,multiplier y (projectAway 1834))

def bits : ℕ × ℕ × ℕ := eval% Depth.separate 160001 166013 172001
  ((prefixKeys atlas 5).flatMap fun x => gains.map fun g => M*g + Depth.key M (g*x))
  (cert.flatMap fun (_,g,b) => mag.flatMap fun x => (backwardKeys M (b*x)).map fun r => M*g + r)

def tag (x : ℕ) : Bool :=
  bits.1.testBit (x%160001) ^^ bits.2.1.testBit (x%166013) ^^ bits.2.2.testBit (x%172001)

def side (g : ℕ) (x : V) : Bool :=
  tag (M*g + min x.val (-x).val)

theorem side_neg (g : ℕ) (x : V) : side g (-x) = side g x := by
  rw [side,neg_neg,min_comm,side]

theorem right : ∀ a ∈ cert, a.2.1 ∈ gains ∧ (a.1:V)*a.2.2 = a.2.1 ∧
    ∀ x ∈ mag, backward (side a.2.1) ((x:V)*a.2.2) = false := by
  iterate 2 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

theorem cover : ∀ y ∈ mag, y%31 ≠ 0 → y ∈ cert.map Prod.fst := by decide +kernel

def Good (b : V) : Prop := ∀ i : Fin 6, ∀ g ∈ gains, side g (sqIter b i.val * g) = true
instance (b : V) : Decidable (Good b) := by unfold Good; infer_instance

private theorem wrap : Wrap M 5 12 := by
  change Wrap ps.prod 5 12
  exact (wrap_parts_iff (by decide) (by decide) (by decide)).mpr (by decide +kernel)

-- Check target residues separately to bound peak kernel memory.
set_option Elab.async false
theorem left : ∀ t ∈ ts, ∀ a ∈ mag, Good ((t:V)+a) ∧ Good ((t:V)-a) := by
  iterate 5 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

theorem vanishes {s : ℕ} {T Z B X Y : ℚ}
    (target : ∃ t ∈ ts, Rep T (t:V)) (hz : Atom Z) (cut : |B| = |T + Z|)
    (hx : Table.Digit X) (hy : Table.Digit Y) (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y) :
    Rep Y (0:ZMod 31) := by
  obtain ⟨b,h,hb⟩ := Depth.translated ok.1 target (test:=Good) left hz cut
  obtain ⟨x,mx,rx⟩ := digit hx
  obtain ⟨y,my,ry⟩ := digit hy
  by_cases zero : y%31 = 0
  · have f := ry.project (by decide : 31 ∣ M)
    rwa [(ZMod.natCast_eq_zero_iff y 31).mpr (Nat.dvd_of_mod_eq_zero zero)] at f
  obtain ⟨⟨u,g,c⟩,mc,rfl⟩ := List.mem_map.mp (cover y my zero)
  have ⟨hg,eq,ng⟩ := right _ mc
  change (u:V)*c = g at eq
  have hh : backward (side g) ((x:V)*c) = false := ng _ mx
  have aux {a : V} (ha : Rep B a) : (x:V)*c = a^(2^s:ℕ)*g := by
    have r := (ha.pow (2^s:ℕ)).mul ry
    rw [e,div_mul_cancel₀ _ ny.ne'] at r
    rw [rx.unique r,mul_assoc,eq]
  have label : backward (side g) (sqIter (b*g) s) = true := by
    apply backward_all _ (wrap (b*g))
    intro i
    rw [scale hg]
    exact h i g hg
  rw [scale hg, sqIter_eq] at label
  rcases hb with hb|hb
  · rw [aux hb,label] at hh
    contradiction
  rw [aux hb] at hh
  rcases Nat.even_or_odd (2^s) with ev|od
  · rw [ev.neg_pow,label] at hh
    contradiction
  rw [od.neg_pow,neg_mul,backward_neg _ (side_neg g),label] at hh
  contradiction

end ThreeFours.QDomain.QuotientSieve
