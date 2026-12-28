import Math.ThreeFours.TwoDigit

set_option autoImplicit false

/-!
# Normal forms for two and three fours

The projection of a two-four expression records a witness for each unary
input. The last split of a three-four expression may involve real operands.
-/

namespace ThreeFours.NormalForms
open QDomain

/-- After removing signs and roots, leave only these six possibilities. -/
inductive Form (n : ℕ) : Prop where
  | literal {k : ℕ} {x : ℝ} : Literal 3 x → |x| = (n:ℝ)^(2^k:ℕ) → Form n
  | fact {k m : ℕ} : Writes 3 (m:ℝ) → m.factorial = n^(2^k:ℕ) → Form n
  | der {k m : ℕ} : Writes 3 (m:ℝ) → numDerangements m = n^(2^k:ℕ) → Form n
  | power {k : ℕ} {x y : ℝ} : Writes 1 x → Writes 2 y →
      (|x|^y = (n:ℝ)^(2^k:ℕ) ∨ |y|^x = (n:ℝ)^(2^k:ℕ)) → Form n
  | irrational {k : ℕ} {x y : ℝ} : Writes 1 x → Writes 2 y → Irrational x →
      x + y = (n:ℝ)^(2^k:ℕ) → Form n
  | split : Split n → Form n

/-- A binary operation followed by any number of signs and roots. -/
def Binary (n : ℕ) : Prop :=
  Split n ∨
  (∃ (k : ℕ) (x y : ℝ), Writes 1 x ∧ Writes 2 y ∧ Irrational x ∧
       x + y = (n:ℝ)^(2^k:ℕ)) ∨
  (∃ (k : ℕ) (x y : ℝ), Writes 1 x ∧ Writes 2 y ∧
      (|x|^y = (n:ℝ)^(2^k:ℕ) ∨ |y|^x = (n:ℝ)^(2^k:ℕ)))

/-- Possible inputs to the last factorial or derangement. -/
def Pred (m n : ℕ) : Prop :=
  m.factorial = n ∨ numDerangements m = n ∨ numDerangements m = n^2

end ThreeFours.NormalForms
