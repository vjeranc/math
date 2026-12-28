import Math.Shared.FiniteChecks
import Math.Shared.Graded
import Math.Shared.Minima
import Math.Shared.CollatzStaircase.Construction

/-! Small checks for the shared host. The full audit runs in a separate job. -/

-- Five rows split three times exercise both odd lengths and empty sublists.
example : ∀ n ∈ [0, 1, 2, 3, 4], n < 5 := by
  iterate 3 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

-- Compose a witness and a lower bound through the shared cost API.
example : IsLeast {k : ℕ | k = 4 ∨ k = 7} 4 := by
  apply ExpressionCost.next_minimum (a := 3)
  · exact Or.inl rfl
  · intro i hi
    change i = 4 ∨ i = 7 at hi
    omega
  · decide

#check ThreeFours.Graded.Build.avoid_two

-- Exercise the base rejection and the first row of the staircase search.
open Stair.Construction
#guard initial.size == 52 * 104
#guard !(initial[cell 230 273]!).testBit 280
#guard ((sweepRow initial 182)[0]!).testBit 0
