import Mathlib

/-! A consecutive window of labelled inputs. A label can be used at most once.
The starting value is independent of the width. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive

inductive Op where
  | add | sub | mul | div
  deriving DecidableEq

instance : Fintype Op :=
  ⟨{.add, .sub, .mul, .div}, by intro op; cases op <;> simp⟩

/-- Rational arithmetic, with explicit failure for division by zero. -/
def Op.apply : Op → ℚ → ℚ → Option ℚ
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div, a, b => if b = 0 then none else some (a / b)

inductive Tree where
  | lit (offset : ℕ)
  | bin (op : Op) (left right : Tree)

def Tree.labels : Tree → List ℕ
  | .lit i => [i]
  | .bin _ a b => a.labels ++ b.labels

def Tree.allowed (e : Tree) (k : ℕ) : Prop :=
  e.labels.Nodup ∧ ∀ i ∈ e.labels, i < k

def Tree.value (x : ℕ) : Tree → Option ℚ
  | .lit i => some ((x : ℚ) + i)
  | .bin op a b => do
    let u ← a.value x
    let v ← b.value x
    op.apply u v

/-- The nonnegative integer t is representable on some subset of the k inputs. -/
def Hits (k x t : ℕ) : Prop :=
  ∃ e : Tree, e.allowed k ∧ e.value x = some (t : ℚ)

def Gap (k x t : ℕ) : Prop :=
  IsLeast {y : ℕ | ¬ Hits k x y} t

end RationalExpressions.Consecutive
