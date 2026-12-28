-- Natural-number formulation adapted from @vjeranc, Left to Solve PR 368327.
-- See LICENSE and NOTICE in this directory.
import Mathlib

/-! The relaxed map permits a triple step at any input, even or odd. -/

namespace RelaxedCollatz

def Step (x y : ℕ) : Prop :=
  y = 3*x + 1 ∨ (Even x ∧ y = x/2)

abbrev Reaches := Relation.ReflTransGen Step

end RelaxedCollatz
