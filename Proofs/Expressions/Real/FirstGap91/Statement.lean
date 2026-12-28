import Math.Shared.RealFours

namespace Proofs.Expressions.Real.FirstGap91
open ThreeFours

def Statement : Prop :=
  IsLeast {n : ℕ | 0 < n ∧ ¬Writes 3 (n : ℝ)} 91 ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → (Writes 3 (n : ℝ) ↔ n ≠ 91)

end Proofs.Expressions.Real.FirstGap91
