-- Adapted from @vjeranc's proof in Left to Solve PR 368316 and the variant in
-- PR 369115. The A261414 inductive statement was formalized by @eltociear.
-- Both use the same signed path here. Added a direct interpretation of odd inputs.
-- See LICENSE and NOTICE in this directory.
import Mathlib

/-! # The inverse maps of A109732 and A261414 -/
namespace InverseCollatz

def Step (n m : ℕ) : Prop :=
  (Even n ∧ m = n / 2) ∨ m = 3 * n - 1

def ReachesOne (n : ℕ) : Prop := Relation.ReflTransGen Step n 1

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

/-- An explicit finite path can be read as an inductive reduction. -/
theorem ReachesOne.reduces {n : ℕ} (h : ReachesOne n) : ReducesToOne n :=
  prepend h .one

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

end InverseCollatz
