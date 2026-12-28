import Proofs.Expressions.Real.MinimumFor91.Residues

namespace ThreeFours.NinetyOne.SmallDiv
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
open Residues
def ps : List ℕ := [2, 7, 11, 13, 31, 43, 61, 73, 113, 127, 131, 19]
def atlas : Chart := ⟨ps,eval% edges ps,eval% targets91 ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : Valid atlas := by decide +kernel
abbrev M := atlas.M
abbrev V := ZMod M
abbrev mag := atlas.mag
abbrev ts := atlas.ts


/-! Each denominator y which is a unit at 31 is assigned c and g with
y*c = g modulo M. This turns the division into a residue test on c*x. -/
def cert : List (ℕ × ℕ × ℕ) := eval% (mag.filter (fun y => y%31 != 0)).map fun y =>
  let a := Nat.gcd y M
  let g := if a ∈ [711854,37466,1] then 711854 else 99773674
  (y,g,Depth.crt ps fun p =>
    if y%p=0 then 1 else g*(((List.range p).find? fun i => y*i%p == 1).getD 0))

def gains : List ℕ := [711854,99773674]

def tries : List ℕ := ts.flatMap fun t => mag.flatMap fun z =>
  [t+z,t+M-z].flatMap fun b => (List.range 16).map fun i =>
    (sqIter (b:V) i).val

def bits : ℕ × ℕ × ℕ := eval% Depth.separate 160001 166013 172001
  (tries.flatMap fun x => gains.map fun g => M*g + Depth.key M (g*x))
  (cert.flatMap fun (_,g,b) => mag.map fun x => M*g + Depth.key M (b*x))

def tag (x : ℕ) : Bool :=
  bits.1.testBit (x%160001) ^^ bits.2.1.testBit (x%166013) ^^ bits.2.2.testBit (x%172001)

def side (g : ℕ) (x : V) : Bool :=
  tag (M*g + min x.val (-x).val)

theorem side_neg (g : ℕ) (x : V) : side g (-x) = side g x := by
  rw [side,neg_neg,min_comm,side]

theorem right : ∀ a ∈ cert, a.2.1 ∈ gains ∧ (a.1:V)*a.2.2 = a.2.1 ∧
    ∀ x ∈ mag, side a.2.1 ((x:V)*a.2.2) = false := by decide +kernel

theorem cover : ∀ y ∈ mag, y%31 ≠ 0 → y ∈ cert.map Prod.fst := by decide +kernel

def Pass (b : V) : Prop := ∀ g ∈ gains, side g (b*(g:V)) = true
instance : DecidablePred Pass := fun b => by unfold Pass; infer_instance

def Good (x : V) : Prop :=
  sqIter x 16 = sqIter x 4 ∧ ∀ i : Fin 16, Pass (sqIter x i.val)

instance (x : V) : Decidable (Good x) := by unfold Good; infer_instance

theorem Good.all {x : V} (h : Good x) (s : ℕ) : Pass (x^(2^s:ℕ)) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s < 16
    · rw [← sqIter_eq]; exact h.2 ⟨s,hs⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hs)
    have e := h.1
    rw [sqIter_eq,sqIter_eq] at e
    rw [pow_add,pow_mul,e,← pow_mul,← pow_add]
    exact ih _ (by omega)

theorem flip (b : V) (h : Pass b) : Pass (-b) := by
  intro g hg
  rw [neg_mul,side_neg]
  exact h _ hg

-- Check target residues separately to bound peak kernel memory.
set_option Elab.async false
private def Check (t : ℕ) := ∀ a ∈ mag, Good ((t:V)+a) ∧ Good ((t:V)-a)
private instance (t : ℕ) : Decidable (Check t) := by unfold Check; infer_instance


private theorem c0 : Check 22538592262056325 := by decide +kernel
private theorem c1 : Check 190346416584846795 := by decide +kernel
private theorem c2 : Check 3577843285102177 := by decide +kernel
private theorem c3 : Check 165186176466854361 := by decide +kernel
private theorem c4 : Check 287000236961568585 := by decide +kernel
private theorem c5 : Check 414421041546540301 := by decide +kernel
private theorem c6 : Check 336164650475175613 := by decide +kernel
private theorem c7 : Check 159740785034581569 := by decide +kernel
private theorem c8 : Check 188955069233513037 := by decide +kernel
private theorem c9 : Check 105063938169568651 := by decide +kernel
private theorem c10 : Check 312241280302115255 := by decide +kernel
private theorem c11 : Check 4702525276151521 := by decide +kernel
private theorem c12 : Check 68574961 := by decide +kernel
private theorem c13 : Check 8281 := by decide +kernel
private theorem c14 : Check 91 := by decide +kernel
theorem left : ∀ t ∈ ts, ∀ a ∈ mag, Good ((t:V)+a) ∧ Good ((t:V)-a) := by
  change ∀ t ∈ ts, Check t
  simp only [ts,atlas,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14⟩


theorem vanishes {k s : ℕ} {Z B X Y : ℚ} (hz : Atom Z)
    (sg : |B| = |(91:ℚ)^(2^k:ℕ) + Z|) (hx : Table.Digit X) (hy : Table.Digit Y)
    (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y) : Rep Y (0:ZMod 31) := by
  obtain ⟨b,hb,h⟩ := translate91 ok (test:=Good) left k hz sg
  obtain ⟨b,hb,h⟩ : ∃ b : V, Rep B b ∧ Pass (b^(2^s:ℕ)) := by
    rcases h with p|p
    · exact ⟨_,p,hb.all s⟩
    refine ⟨_,p,?_⟩
    rcases Nat.even_or_odd (2^s) with f|f
    · rw [f.neg_pow]; exact hb.all _
    rw [f.neg_pow]; exact flip _ (hb.all _)
  have digit {x : ℚ} (h : Table.Digit x) : ∃ t ∈ mag, Rep x (t:V) := by
    simpa only [abs_of_nonneg h.1] using ok.1.digit h.2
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


end ThreeFours.NinetyOne.SmallDiv
