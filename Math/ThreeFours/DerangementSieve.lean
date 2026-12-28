import Math.ThreeFours.DerangementMasks
import Math.ThreeFours.Exclusion

/-! A translated sum can meet a derangement only at depth zero or one.
At depth one the square, unless trivial, has residue nine modulo sixteen. -/
namespace ThreeFours.QDomain.Der
open Nat Checks Depth DerangementMasks
set_option autoImplicit false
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

abbrev Rejects {M : ℕ} (allowed : ZMod M → Bool) (x : ZMod M) : Prop :=
  allowed x = false ∧ allowed (-x) = false ∧ ((x*x).val % 16 = 9 → allowed (x*x) = false)

theorem excludes {c : Chart} {allowed : ZMod c.M → Bool} {T Z B : ℚ} {m s : ℕ}
    (ok : c.Closed) (target : ∃ t ∈ c.ts, Rep T (t:ZMod c.M)) (divides : 16 ∣ c.M)
    (im : allowed (orient m (D m : ZMod c.M)) = true)
    (finite : ∀ t ∈ c.ts, ∀ z ∈ c.mag,
      Rejects allowed ((t:ZMod c.M)+z) ∧ Rejects allowed ((t:ZMod c.M)-z))
    (hz : Atom Z) (hb : 0 < B) (sg : |B| = |T+Z|) (e : B^(2^s:ℕ) = (D m:ℚ)) : False := by
  obtain ⟨x,⟨a,b,sqTest⟩,h⟩ := translated ok target (test:=Rejects allowed) finite hz sg
  unfold orient at im
  have direct (f : B = D m) : False := by
    subst B
    rcases h with h|h
    · rw [(Rep.nat (D m)).unique h] at im
      split_ifs at im <;> simp [a,b] at im
    · rw [(Rep.nat (D m)).unique h,neg_neg] at im
      split_ifs at im <;> simp [a,b] at im
  rcases depths hb e with d|⟨eq,ev⟩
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
    rw [← (Rep.nat _).unique u,ZMod.val_natCast,Nat.mod_mod_of_dvd _ divides]
    exact sq9
  rw [ite_eq_left ev,(Rep.nat _).unique u,sqTest q] at im
  contradiction

end ThreeFours.QDomain.Der
