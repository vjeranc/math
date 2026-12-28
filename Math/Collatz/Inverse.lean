-- Adapted from @vjeranc's proof in Left to Solve PR 368316 and the variant in
-- PR 369115. The A261414 inductive statement was formalized by @eltociear.
-- Both use the same signed path here. Added a direct interpretation of odd inputs.
-- See LICENSE and NOTICE in this directory.
import Math.Shared.CollatzStaircase

/-! # The inverse maps of A109732 and A261414 -/
namespace InverseCollatz

def Step (n m : ℕ) : Prop :=
  (Even n ∧ m = n / 2) ∨ m = 3 * n - 1

def ReachesOne (n : ℕ) : Prop := Relation.ReflTransGen Step n 1

/-- View the positive half of the signed staircase walk as a path in ℕ. -/
theorem positive_walk {a b : ℤ} (h : Stair.Walk a b) (ha : 0 < a) :
    Relation.ReflTransGen Step a.toNat b.toNat := by
  induction h with
  | refl => exact .refl
  | @tail c d h hs ih =>
    have hv := (Stair.sign h).1 ha
    apply ih.tail
    rcases hs with hs | hs
    · exact Or.inl ⟨⟨d.toNat,by omega⟩,by omega⟩
    exact Or.inr (by omega)

/-- Van der Poorten's conjecture in natural coordinates. -/
theorem a109732 (n : ℕ) (hn : 1 ≤ n) : ReachesOne n := by
  have h : Stair.Walk n 1 :=
    Stair.join (Or.inl ⟨by omega,by decide⟩) (by decide)
      (fun _ => Stair.closed) (fun _ _ => Stair.cases_ok) Stair.init
  simpa [ReachesOne] using positive_walk h (by omega)

/-- Equivalent formulation from the A261414 statement. -/
inductive ReducesToOne : ℕ → Prop
  | one : ReducesToOne 1
  | half (n : ℕ) : Even n → ReducesToOne (n / 2) → ReducesToOne n
  | triple (n : ℕ) : ReducesToOne (3 * n - 1) → ReducesToOne n

private theorem prepend {a b : ℕ} (h : Relation.ReflTransGen Step a b) :
    ReducesToOne b → ReducesToOne a := by
  induction h with
  | refl => exact id
  | @tail c d _ hs ih =>
    intro rd
    apply ih
    rcases hs with ⟨he,rfl⟩ | rfl
    · exact .half c he rd
    · exact .triple c rd

theorem a261414 (n : ℕ) (hn : 0 < n) : ReducesToOne n :=
  prepend (a109732 n hn) .one

/-- The closure under the two generation rules in the original odd coordinates. -/
inductive Generated : ℕ → Prop
  | one : Generated 1
  | grow {m} : Generated m → Generated (2*m+1)
  | divide {m} : Generated (3*m) → Generated m

theorem generate {n : ℕ} (h : ReducesToOne n) (hn : 0 < n) :
    Generated (2*n-1) := by
  induction h with
  | one => exact .one
  | half n he _ ih =>
    obtain ⟨k,hk⟩ := he
    have g := Generated.grow (ih (by omega))
    rwa [show 2*(2*(n/2)-1)+1 = 2*n-1 by omega] at g
  | triple n _ ih =>
    apply Generated.divide
    rw [show 3*(2*n-1) = 2*(3*n-1)-1 by omega]
    exact ih (by omega)

theorem all_odd (m : ℕ) (hm : Odd m) : Generated m := by
  obtain ⟨k,hk⟩ := hm
  have g := generate (a261414 (k+1) (by omega)) (by omega)
  rwa [show 2*(k+1)-1 = m by omega] at g

theorem power_plus_one (n : ℕ) (hn : 1 ≤ n) : Generated (2^n+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact all_odd _ ⟨2^k, by rw [pow_succ']⟩

end InverseCollatz
