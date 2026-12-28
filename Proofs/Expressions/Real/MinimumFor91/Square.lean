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
def invs (l : List ℕ) : List ℕ := (l.filter (fun z => z.gcd M == 1)).map fun z => Depth.frac ps 1 z
def ti : List ℕ := eval% invs ts
def zi : List ℕ := eval% invs zs

theorem digit {x : ℚ} (w : Table.Digit x) : ∃ t ∈ mag, Rep x (t:V) := by
  simpa only [abs_of_nonneg w.1] using ok.1.digit w.2

private theorem targetInverses : ∀ t ∈ ts, ∃ i ∈ ti, (t:V)*i = 1 := by decide +kernel
private theorem inverses : ∀ t ∈ zs, Nat.Coprime t M → ∃ i ∈ zi, (t:V)*i = 1 := by decide +kernel
private theorem included : ∀ t ∈ mag, t%31 ≠ 0 → t ∈ zs := by decide +kernel

theorem low (w : Digit Z) (l : p Z ≤ 0) : ∃ z ∈ zs, Rep Z (z:V) := by
  obtain ⟨z,m,hz⟩ := digit ⟨w.1.le,w.2⟩
  refine ⟨z,included _ m ?_,hz⟩
  intro f
  have g := hz.project (by decide : 31 ∣ M)
  rw [(ZMod.natCast_eq_zero_iff z 31).mpr (Nat.dvd_of_mod_eq_zero f)] at g
  exact l.not_gt (Growth.high ⟨w.1.le,w.2⟩ w.1 g)

-- The ring representative is unique for each rational with admissible denominator.
theorem stretch (w : Digit Z) (l : p Z ≤ 0) (e : Stretch Z U) :
    ∃ t ∈ ts ++ ti, ∃ z ∈ zs, ∃ s : ℕ, Rep U ((t:V)*(z:V)^(2^s:ℕ)) := by
  obtain ⟨z,mz,hz⟩ := low w l
  obtain ⟨k,s,f⟩ := e
  obtain ⟨t,mt,rt⟩ := ok.hit k
  change Rep (T k) (t:V) at rt
  rcases f with f|f
  · exact ⟨t,List.mem_append_left _ mt,z,mz,s,f.symm ▸ rt.mul (hz.pow _)⟩
  obtain ⟨i,mi,v⟩ := targetInverses _ mt
  have inv : Rep (T k)⁻¹ (i:V) := by
    refine ⟨1,↑(91^(2^k:ℕ):ℕ),by positivity,?_,?_,?_⟩
    · push_cast
      have h := rt.unique (by simpa [T] using Rep.nat (M:=M) (91^(2^k:ℕ)))
      rw [show (91:V)^(2^k:ℕ) = t by simpa using h.symm]
      exact isUnit_of_mul_isUnit_left (y := (i:V)) (by rw [v]; exact isUnit_one)
    · push_cast
      exact inv_mul_cancel₀ (Tpos k).ne'
    · have h := rt.unique (by simpa [T] using Rep.nat (M:=M) (91^(2^k:ℕ)))
      push_cast at h ⊢
      rw [← h,mul_comm,v]
  refine ⟨i,List.mem_append_right _ mi,z,mz,s,?_⟩
  rw [show U=(T k)⁻¹*Z^(2^s:ℕ) by rw [f,inv_mul_cancel_left₀ (Tpos k).ne']]
  exact inv.mul (hz.pow _)

theorem rescaled (w : Digit Z) (l : p Z ≤ 0) {k : ℕ} (e : Table.Scale (T k) Z U)
    {u : V} (hu : Rep U u) :
    ∃ t ∈ ts ++ ti, ∃ z ∈ zs ++ zi,
      u = (t:V)*(z:V) ∧ (t ∈ ts ∨ z ∈ zs) := by

  rcases e with f|f|f
  · obtain ⟨z,mz,hz⟩ := low w l
    obtain ⟨t,mt,rt⟩ := ok.hit k
    obtain ⟨i,mi,v⟩ := targetInverses _ mt
    change Rep (T k) (t:V) at rt
    rw [f] at rt
    have id := rt.unique (hu.mul hz)
    have tu : IsUnit (t:V) := isUnit_of_mul_isUnit_left (y:=(i:V)) (by rw [v]; exact isUnit_one)
    rw [id] at tu
    obtain ⟨j,mj,a⟩ := inverses _ mz ((ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_right tu))
    refine ⟨t,List.mem_append_left _ mt,j,List.mem_append_right _ mj,?_,.inl mt⟩
    rw [id,mul_assoc,a,mul_one]
  · obtain ⟨z,mz,hz⟩ := low w l
    obtain ⟨t,mt,rt⟩ := ok.hit k
    change Rep (T k) (t:V) at rt
    refine ⟨t,List.mem_append_left _ mt,z,List.mem_append_left _ mz,?_,.inr mz⟩
    rw [f] at hu
    exact hu.unique (rt.mul hz)
  · obtain ⟨z,mz,hz⟩ := low w l
    obtain ⟨t,mt,rt⟩ := ok.hit k
    obtain ⟨i,mi,v⟩ := targetInverses _ mt
    change Rep (T k) (t:V) at rt
    rw [f] at hz
    refine ⟨i,List.mem_append_right _ mi,z,List.mem_append_left _ mz,?_,.inr mz⟩
    rw [hz.unique (rt.mul hu),← mul_assoc,mul_comm (i:V),v,one_mul]

private def orient {q : ℕ} (m : ℕ) (x : ZMod q) : ZMod q :=
  if m%2=0 then x else -x

private theorem project {q mask : ℕ} [NeZero q] (div : q ∣ M)
    (table : ∀ i : Fin (2*q),
      Nat.testBit mask (orient i.val (derMod (2*q) i.val : ZMod q)).val = true) (m : ℕ) :
    Nat.testBit mask ((orient m (D m : V)).val % q) = true := by
  have : NeZero M := ⟨by decide⟩
  have eq : ((orient m (D m : V)).val : ZMod q) = orient m (D m : ZMod q) := by
    have e := congrArg (ZMod.castHom div (ZMod q)) (ZMod.natCast_zmod_val (orient m (D m : V)))
    rw [map_natCast] at e
    unfold orient at *
    split_ifs at * <;> simpa only [map_natCast,map_neg] using e
  have pos : 0 < 2*q := Nat.mul_pos (by decide) (NeZero.pos _)
  have mod : (D m : ZMod q) = (derMod (2*q) (m%(2*q)) : ZMod q) := by
    rw [← der_period _ _ pos (even_two_mul _)]
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr
      (Nat.mod_mod_of_dvd _ (dvd_mul_left q 2)).symm
  rw [← ZMod.val_natCast,eq,mod]
  have h := table ⟨m%(2*q),Nat.mod_lt _ pos⟩
  simp only [orient,Nat.mod_mod_of_dvd _ (dvd_mul_right 2 q)] at h ⊢
  exact h

/-- Keep the parity of the index synchronized across all prime coordinates. -/
def masks : List (ℕ × ℕ) := eval% ps.map fun q =>
  (q, (List.range (2*q)).foldl (fun w i =>
    w ||| (1 <<< ((if i%2=0 then derMod (2*q) i else 2*q - derMod (2*q) i) % q))) 0)

def allowed (x : V) : Bool := masks.all fun a => a.2.testBit (x.val % a.1)

theorem image (m : ℕ) : allowed (orient m (D m : V)) = true := by
  have covers : ∀ a ∈ masks, a.1 ≠ 0 ∧ a.1 ∣ M ∧ ∀ i : Fin (2*a.1),
      a.2.testBit (orient i.val (derMod (2*a.1) i.val : ZMod a.1)).val = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨n,d,e⟩ := covers _ ha
  let : NeZero a.1 := ⟨n⟩
  exact project d e m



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
