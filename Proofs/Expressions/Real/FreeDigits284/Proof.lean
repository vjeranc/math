import Proofs.Expressions.Real.FreeDigits284.Statement
import Math.Decimal.Rules
import VerifiedSchanuel

set_option autoImplicit false

namespace ThreeFours.Decimal
open ThreeFours.Graded
variable {i n : ℕ}

/-- This applies equally to exact digit inventories and to restricted alphabets. -/
theorem missing {G : Type*} [AddMonoid G] {L : G → ℝ → Prop} (cost : G →+ ℕ)
    (allowed : ∀ {g x}, L g x → Allowed (cost g) x) {g : G} (hi : cost g ≤ 2)
    (t : Goal n) : ¬ Build L Unary Binary g (n:ℝ) := fun w =>
  avoids OAI.NumberTheory.Transcendence.schanuel (w.map cost allowed) hi ⟨n,t,Nat.abs_cast n⟩

theorem missing_family (hi : i ≤ 2) (k : ℕ) : ¬ Expr i ((284+338954*k:ℕ):ℝ) := by
  apply missing (AddMonoidHom.id ℕ) (fun h => h) hi
  refine ⟨by omega,?_⟩
  rw [show (284+338954*k)%M=284 by unfold M; omega]
  decide

theorem missing_284 (hi : i ≤ 2) : ¬ Expr i (284:ℝ) := by
  simpa using missing_family hi 0

theorem missing_four (hi : i ≤ 2) : ¬ ThreeFours.Writes i (284:ℝ) :=
  fun w => missing_284 hi (of_four w)

theorem missing_stock {s : Stock} (h : s.card ≤ 2) : ¬ Uses s 284 :=
  fun w => missing_284 h (w.map count Ink.allowed)

/-- Concatenating 7 and 1, then multiplying by 4, attains the bound. -/
theorem three_suffice : Uses (({7,1} : Stock) + {4}) 284 := by
  have a : Uses {7,1} 71 := .lit (.two 7 1 (.inl (by norm_num)))
  have b : Uses {4} 4 := .lit (.one 4 (.inl (by norm_num)))
  rw [show (284:ℝ) = 71*4 by norm_num]
  exact a.binary b .mul

theorem minimum_284 :
    IsLeast {k : ℕ | ∃ s : Stock, s.card = k ∧ Uses s 284} 3 := by
  refine ⟨⟨_,rfl,three_suffice⟩,?_⟩
  rintro k ⟨s,rfl,w⟩
  exact Nat.lt_of_not_ge (fun h => missing_stock h w)

/-- The lower bound concerns any two freely chosen digits, even when they differ. -/
alias no_two_digits_for_284_progression := missing_family

end ThreeFours.Decimal

namespace Proofs.Expressions.Real.FreeDigits284
open ThreeFours.Decimal

theorem proof : Statement :=
  ⟨minimum_284, fun _ hi => missing_family hi⟩

#print axioms proof
end Proofs.Expressions.Real.FreeDigits284
