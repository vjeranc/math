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

end ThreeFours.Decimal

/-! ## Exact digit inventories -/

namespace ThreeFours.Decimal
open ThreeFours.Graded

/-- An exact inventory, with repeated digits counted separately. -/
abbrev Stock := Multiset (Fin 10)

def count : Stock →+ ℕ where
  toFun := Multiset.card
  map_zero' := rfl
  map_add' := Multiset.card_add

/-- All literal forms of length one and two, in either chosen order. -/
inductive Ink : Stock → ℝ → Prop where
  | one (d : Fin 10) {x : ℝ} :
      x=d.val ∨ x=d.val/10 ∨ x=d.val/9 → Ink {d} x
  | two (d e : Fin 10) {x : ℝ} :
      x=10*d.val+e.val ∨ x=d.val+e.val/10 ∨ x=(10*d.val+e.val)/100 ∨
      x=d.val+e.val/9 ∨ x=d.val/10+e.val/90 ∨ x=(10*d.val+e.val)/99 → Ink {d,e} x

theorem Ink.allowed {s : Stock} {x : ℝ} (h : Ink s x) : Allowed (count s) x := by
  cases h with
  | one d e => exact .inl ⟨rfl,d.val,by omega,e⟩
  | two d e h =>
    refine .inr ⟨le_rfl,?_⟩
    have a : (d.val:ℝ) ≤ 9 := by exact_mod_cast (show d.val ≤ 9 by omega)
    have b : (e.val:ℝ) ≤ 9 := by exact_mod_cast (show e.val ≤ 9 by omega)
    change |x| < (10:ℝ)^2
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [abs_of_nonneg (by positivity)] <;> linarith

abbrev Uses := Build Ink Unary Binary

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

end ThreeFours.Decimal
