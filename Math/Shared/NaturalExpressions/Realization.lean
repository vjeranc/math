import Math.Shared.NaturalExpressions.Leaves
import Math.Shared.RealFours
import Math.Shared.Minima

/-! A charge-preserving interpretation of natural expression trees in the real
grammar. Only the leaves need to be justified. The real grammar can have more
expressions, so this gives an inclusion of costs, not equality. -/
namespace ThreeFours.Quotient
open Letters.Variety
set_option autoImplicit false
variable {L : ℕ → ℕ → Prop} {k n b : ℕ}

theorem Tree.realize (e : Tree L k)
    (leaf : ∀ a i, a ∈ used e → L a i → Writes i (a : ℝ)) :
    Writes k (run id e : ℝ) := by
  induction e with
  | atom a i h => exact leaf a i (by simp [used]) h
  | fact t ih => exact (ih leaf).fact
  | der t ih => exact (ih leaf).der
  | add s t ih jh | mul s t ih jh | pow s t ih jh =>
    have u := ih (fun a i h => leaf a i (Finset.mem_union.mpr (.inl h)))
    have v := jh (fun a i h => leaf a i (Finset.mem_union.mpr (.inr h)))
    first
    | simpa only [run,id_eq,Nat.cast_add] using u.add v
    | simpa only [run,id_eq,Nat.cast_mul] using u.mul v
    | have ok : PowOK (run id s : ℝ) (run id t : ℝ) := by
        rcases (Nat.cast_nonneg (α := ℝ) (run id s)).eq_or_lt with h|h
        · exact .inr (.inl ⟨h.symm,Nat.cast_nonneg _⟩)
        exact .inl h
      simpa only [run,id_eq,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (run id s)),Real.rpow_natCast,
        Nat.cast_pow] using u.pow v ok

theorem costs_subset_real (leaf : ∀ a i, L a i → Writes i (a : ℝ)) (n : ℕ) :
    costs L id n ⊆ {j : ℕ | Writes j (n : ℝ)} := by
  rintro k ⟨e, rfl⟩
  exact e.realize (fun a i _ => leaf a i)

/-- Any lower bound from an exact real minimum applies to the restricted grammar. -/
theorem natural_lower (leaf : ∀ a i, L a i → Writes i (a : ℝ))
    (h : IsLeast {j : ℕ | Writes j (n : ℝ)} b) (w : k ∈ costs L id n) : b ≤ k :=
  ExpressionCost.lower_of_inclusion (costs_subset_real leaf n) h w

end ThreeFours.Quotient
