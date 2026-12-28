import Proofs.Expressions.Real.MinimumFor91.DerSum
import Proofs.Expressions.Real.MinimumFor91.Scale

namespace ThreeFours.NinetyOne.Square
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

open Residues
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {Z U B : ℚ}
def ps : List ℕ := [16, 11, 19, 31, 41, 43, 53, 79]
def c : Chart := ⟨ps,eval% edges ps,eval% targets91 ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : Valid c := by decide +kernel
abbrev M := c.M
abbrev V := ZMod M
abbrev mag := c.mag
abbrev ts := c.ts

def zs := eval% c.mag.filter (fun z => z%31 != 0)
def invs (l : List ℕ) : List ℕ := c.inverseResidues l
def ti : List ℕ := eval% invs ts
def zi : List ℕ := eval% invs zs

theorem digit {x : ℚ} (w : Table.Digit x) : ∃ t ∈ mag, Rep x (t:V) :=
  ok.1.nonnegative_digit w

private theorem targetInverses : ∀ t ∈ ts, ∃ i ∈ ti, (t:V)*i = 1 := by decide +kernel
private theorem inverses : ∀ t ∈ zs, Nat.Coprime t M → ∃ i ∈ zi, (t:V)*i = 1 := by decide +kernel
private theorem included : ∀ t ∈ mag, t%31 ≠ 0 → t ∈ zs := by decide +kernel

theorem low (w : Digit Z) (l : p Z ≤ 0) : ∃ z ∈ zs, Rep Z (z:V) :=
  ok.1.low_digit (by decide) included ⟨w.1.le,w.2⟩ w.1 l

theorem stretch (w : Digit Z) (l : p Z ≤ 0) (e : Stretch Z U) :
    ∃ t ∈ ts ++ ti, ∃ z ∈ zs, ∃ s : ℕ, Rep U ((t:V)*(z:V)^(2^s:ℕ)) :=
  ok.stretch (low w l) targetInverses e

theorem rescaled (w : Digit Z) (l : p Z ≤ 0) {k : ℕ} (e : Table.Scale (T k) Z U)
    {u : V} (hu : Rep U u) :
    ∃ t ∈ ts ++ ti, ∃ z ∈ zs ++ zi,
      u = (t:V)*(z:V) ∧ (t ∈ ts ∨ z ∈ zs) := by
  simpa only [pow_one] using scale_residue (low w l) (ok.hit k) (Tpos k).ne'
    targetInverses inverses (by decide : (1:ℕ) ≠ 0) (by rwa [pow_one]) hu

open DerangementMasks (orient)

def masks : List (ℕ × ℕ) := eval% DerangementMasks.masks ps
def allowed (x : V) : Bool := DerangementMasks.allowed masks x

theorem image (m : ℕ) : allowed (orient m (D m : V)) = true :=
  DerangementMasks.image (M := M) (ms := masks) (by decide) (by decide +kernel) m

def rejects (x : V) : Prop := (x*x).val % 16 = 9 → allowed (x*x) = false
instance (x : V) : Decidable (rejects x) := by unfold rejects; infer_instance

private theorem finite : (∀ t ∈ ts, ∀ z ∈ zs ++ zi, rejects ((t:V)*z)) ∧
    (∀ t ∈ ts ++ ti, ∀ z ∈ zs, rejects ((t:V)*z)) := by decide +kernel

theorem excludes {k m : ℕ} (w : Digit Z) (l : p Z ≤ 0) (hb : 0 < B) (e : Table.Scale (T k) Z B)
    (eq : B^2 = (D m:ℚ)) (ev : m%2=0) (one : D m ≠ 1) : False := by
  have nsq : IsSquare (D m) := Rat.isSquare_natCast_iff.mp ⟨B,by rw [← eq,sq]⟩
  have sq9 := DerSum.square9 nsq ev one
  obtain ⟨a,ha⟩ := nsq
  have h : B = a := by
    refine (pow_left_inj₀ hb.le (Nat.cast_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp ?_
    rw [eq,ha,Nat.cast_mul,sq]
  have r : Rep B (a:V) := by rw [h]; exact Rep.nat _
  obtain ⟨t,mt,z,mz,f,or⟩ := rescaled w l e r
  have c : rejects (a:V) := by
    rw [f]
    exact or.elim (fun d => finite.1 _ d _ mz) (fun d => finite.2 _ mt _ d)
  have im := image m
  rw [orient,ite_eq_left ev,ha,Nat.cast_mul] at im
  have p : ((a:V)*a).val%16 = 9 := by
    rw [← Nat.cast_mul,← ha,ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ M)]
    exact sq9
  rw [c p] at im
  contradiction

end ThreeFours.NinetyOne.Square
