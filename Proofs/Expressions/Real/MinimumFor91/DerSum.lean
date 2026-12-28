import Proofs.Expressions.Real.MinimumFor91.Residues

namespace ThreeFours.NinetyOne.DerSum
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
open Residues
local notation "D" => numDerangements

theorem square9 {m : ℕ} (sq : IsSquare (D m)) (ev : m%2=0) (large : D m ≠ 1) :
    D m%16 = 9 := by
  by_contra neq
  have md : D m%16 = 1 := by
    rw [der_period 16 m (by decide) (by decide)] at neq ⊢
    have test : ∀ i : Fin 16, i.val%2=0 → derMod 16 i.val ≠ 9 → derMod 16 i.val = 1 := by decide
    exact test ⟨m%16,by omega⟩ (by simp [ev]) neq
  apply large
  rw [der_period 16 m (by decide) (by decide)] at md
  have table : ∀ i : Fin 16, derMod 16 i.val = 1 → i.val % 8 = 0 ∨ i.val % 8 = 2 := by decide
  have h : m%8=0 ∨ m%8=2 := by simpa using table ⟨m%16,by omega⟩ md
  by_cases lg : 8 ≤ m
  · rcases h with h|h
    · exact (der_zero_mod_eight lg h sq).elim
    · exact (Der.two_mod_eight lg h sq).elim
  obtain rfl|rfl : m=0 ∨ m=2 := by omega
  all_goals decide

def ps : List ℕ := [16, 7, 11, 13, 19, 31, 41, 43, 53, 61, 73, 79, 101, 131]
def c : Chart := ⟨ps,eval% edges ps,eval% targets91 ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : Valid c := by decide +kernel
abbrev M := c.M
abbrev V := ZMod M
abbrev mag := c.mag
abbrev ts := c.ts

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


def rejects (x : V) : Prop :=
  allowed x = false ∧ allowed (-x) = false ∧ ((x*x).val % 16 = 9 → allowed (x*x) = false)

instance (x : V) : Decidable (rejects x) := by unfold rejects; infer_instance

theorem finite : ∀ t ∈ c.ts, ∀ z ∈ c.mag,
    rejects ((t:V)+z) ∧ rejects ((t:V)-z) := by decide +kernel

theorem excludes {k m s : ℕ} {Z B : ℚ} (hz : Atom Z) (hb : 0 < B)
    (sg : |B| = |(91:ℚ)^(2^k:ℕ)+Z|) (e : B^(2^s:ℕ) = (D m:ℚ)) : False := by
  obtain ⟨x,⟨a,b,c⟩,h⟩ := translate91 ok (test:=rejects) finite k hz sg
  have im := image m
  unfold orient at im
  have direct (f : B = D m) : False := by
    subst B
    rcases h with h|h
    · rw [(Rep.nat (D m)).unique h] at im
      split_ifs at im <;> simp [a,b] at im
    · rw [(Rep.nat (D m)).unique h,neg_neg] at im
      split_ifs at im <;> simp [a,b] at im
  rcases Der.depths hb e with d|⟨eq,ev⟩
  · exact direct d
  by_cases one : D m = 1
  · apply direct
    rw [one,Nat.cast_one] at eq ⊢
    nlinarith
  have nsq : IsSquare (D m) := Rat.isSquare_natCast_iff.mp ⟨B,by rw [← eq,sq]⟩
  have sq9 := square9 nsq ev one
  have u : Rep ((D m):ℚ) (x*x) := by
    rw [← eq,sq]
    rcases h with h|h
    · exact h.mul h
    · simpa only [neg_mul_neg] using h.mul h
  have q : (x*x).val%16 = 9 := by
    rw [← (Rep.nat _).unique u,ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ M)]
    exact sq9
  rw [ite_eq_left ev,(Rep.nat _).unique u,c q] at im
  contradiction

end ThreeFours.NinetyOne.DerSum
