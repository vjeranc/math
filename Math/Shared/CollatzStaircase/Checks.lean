-- Adapted from @vjeranc, lefttosolve2/open-math-agents PR 368327, Apache 2.0.
import Math.Shared.CollatzStaircase.Table
import Mathlib.Tactic.IntervalCases

/-! The table is a candidate. Check closure, the starting bit and the
finite base cases in the kernel. These tests use only the generated
values, independently of the search algorithm and its stopping rule. -/

namespace Stair

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Check two rows at a time to bound memory during kernel reduction. -/
theorem blocks {i : Nat} (h : i < 26) : allN (fun j => checkRow (2*i+j)) 2 = true := by
  interval_cases i <;> decide +kernel

theorem closed {r : Nat} (h : r < 52) : checkRow r = true := by
  have H := allN_spec (blocks (i := r/2) (by omega)) (i := r%2) (by omega)
  simpa only [Nat.div_add_mod] using H

theorem init : (masks 182 182).testBit 0 = true := by decide +kernel

lemma cases_ok {i j : Nat} (hi : i < 8) (hj : j < 11) : small i j = true := by
  interval_cases i <;> interval_cases j <;> decide +kernel

end Stair
