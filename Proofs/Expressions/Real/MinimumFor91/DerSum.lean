import Math.ThreeFours.DerangementMasks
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

open DerangementMasks (orient)

def masks : List (ℕ × ℕ) := eval% DerangementMasks.masks ps
def allowed (x : V) : Bool := DerangementMasks.allowed masks x

theorem image (m : ℕ) : allowed (orient m (D m : V)) = true :=
  DerangementMasks.image (M := M) (ms := masks) (by decide) (by decide +kernel) m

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
