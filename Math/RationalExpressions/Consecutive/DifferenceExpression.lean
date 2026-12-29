import Math.RationalExpressions.Consecutive.Grammar

/-! Certificates for targets that can be built from disjoint differences.
The numerical result is independent of the starting input. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive

inductive DifferenceExpression where
  | d (i j : ℕ)
  | add (a b : DifferenceExpression)
  | sub (a b : DifferenceExpression)
  | mul (a b : DifferenceExpression)

def DifferenceExpression.tree : DifferenceExpression → Tree
  | .d i j => .bin .sub (.lit i) (.lit j)
  | .add a b => .bin .add a.tree b.tree
  | .sub a b => .bin .sub a.tree b.tree
  | .mul a b => .bin .mul a.tree b.tree

def DifferenceExpression.result : DifferenceExpression → ℤ
  | .d i j => (i : ℤ) - j
  | .add a b => a.result + b.result
  | .sub a b => a.result - b.result
  | .mul a b => a.result * b.result

theorem DifferenceExpression.value (w : DifferenceExpression) (x : ℕ) :
    w.tree.value x = some (w.result : ℚ) := by
  induction w <;> simp [tree, result, Tree.value, Op.apply, *]

namespace DifferenceExpression

/-- Consecutive entries certify targets y through y+n-1. -/
def check (k : ℕ) : ℕ → ℕ → List DifferenceExpression → Bool
  | _, 0, _ => true
  | _, _+1, [] => false
  | y, n+1, w :: ws =>
    decide (w.result = (y : ℤ) ∧ w.tree.labels.Nodup ∧ (∀ i ∈ w.tree.labels, i < k)) &&
      check k (y+1) n ws

theorem check_sound {k start n y : ℕ} {ws : List DifferenceExpression}
    (h : check k start n ws = true) (x : ℕ) (lo : start ≤ y) (hi : y < start + n) :
    Hits k x y := by
  induction n generalizing start ws with
  | zero => omega
  | succ n ih =>
    cases ws with
    | nil => simp [check] at h
    | cons w ws =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases lo.eq_or_lt with rfl | lt
      · exact ⟨w.tree, h.1.2, by rw [w.value, h.1.1, Int.cast_natCast]⟩
      exact ih h.2 lt (by omega)

scoped instance : Add DifferenceExpression := ⟨.add⟩
scoped instance : Sub DifferenceExpression := ⟨.sub⟩
scoped instance : Mul DifferenceExpression := ⟨.mul⟩

end DifferenceExpression
end RationalExpressions.Consecutive
