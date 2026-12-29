import Math.RationalExpressions.Consecutive.Replacement

/-! A cancellation in two sums of fractions can be replaced inside any
legal expression by a single quotient using two fewer labels. -/
set_option autoImplicit false
namespace Proofs.Expressions.Rational.ConsecutiveInputs.MatchedInputs.Cancellation
open RationalExpressions.Consecutive
open Tree

local infixl:65 " -' " => Tree.bin Op.sub
local infixl:70 " *' " => Tree.bin Op.mul
local infixl:70 " /' " => Tree.bin Op.div

def original : Tree :=
  (lit 5 /' lit 1 -' lit 6 /' lit 2) *' (lit 12 /' lit 9 -' lit 13 /' lit 10) *'
    lit 0 *' lit 4 *' lit 7 *' lit 11 -' (lit 15 -' lit 3)

def reduced : Tree :=
  ((lit 4 -' lit 13) *' (lit 15 -' lit 5) *' (lit 12 -' lit 6) *' (lit 11 -' lit 7))
    /' (lit 1 *' lit 2 *' lit 9 *' lit 10)

theorem original_allowed : original.allowed 16 := by
  unfold Tree.allowed
  decide

private theorem values (x : ℕ) : reduced.value x = original.value x := by
  have h1 : (x : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (x : ℚ) + 2 ≠ 0 := by positivity
  have h9 : (x : ℚ) + 9 ≠ 0 := by positivity
  have h10 : (x : ℚ) + 10 ≠ 0 := by positivity
  norm_num [original, reduced, Tree.value, Op.apply, h1, h2, h9, h10, mul_ne_zero]
  field_simp
  ring

theorem reduction : reduced.Replaces original := by
  refine ⟨?_, fun _ => ?_, values⟩
  · intro i
    simp [reduced, original, Tree.labels]
    omega
  · decide

theorem shifted_reduction (s : ℕ) : (reduced.shift s).Replaces (original.shift s) :=
  reduction.shift s

end Proofs.Expressions.Rational.ConsecutiveInputs.MatchedInputs.Cancellation
