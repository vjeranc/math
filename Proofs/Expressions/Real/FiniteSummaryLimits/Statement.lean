import Math.FourCountBounds.Minimum
import Math.FourCountBounds.Prefix
import Math.FourCountBounds.Contexts

namespace Proofs.Expressions.Real.FiniteSummaryLimits
open ThreeFours ThreeFours.Tape
universe u

/-- Limits on bit certificates, fixed leading bits and residues, and finite
state summaries of expressions under addition of one and square root. -/
def Statement : Prop :=
  (∀ n : ℕ, Writes 1 (n:ℝ) → 265 ≤ n → ∀ s, Observed n s → Finset.range n.log2 ⊆ s) ∧
  (∀ t : ℕ, ∃ n : ℕ, Writes 1 (n:ℝ) ∧ ∀ s, Observed n s → t < s.card) ∧
  (∀ m k t : ℕ, 0 < m →
    ∃ x y : ℕ, t ≤ x ∧ t ≤ y ∧ k ≤ x.log2 ∧ y.log2 = x.log2 ∧
      highBits k x = highBits k y ∧ x % m = y % m ∧ Batch.Minimum x 1 ∧ Batch.Minimum y 2) ∧
  (∀ (S : Type u) [Finite S] (n : ℕ), 2 ≤ n → ∀ q : Contexts.Expr → S, ¬Contexts.Reads q n)

end Proofs.Expressions.Real.FiniteSummaryLimits
