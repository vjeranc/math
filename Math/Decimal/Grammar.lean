import Math.Shared.Graded
import Math.Shared.RealFours

set_option autoImplicit false

/-!
# Expressions over decimal digits

`Uses` records the multiset of written digits. `Expr` keeps only their count
and enlarges the permitted literals. `Ink.allowed` and `of_four` relate these
two semantics and the original puzzle with fours.
-/

namespace ThreeFours.Decimal
open ThreeFours.Graded

inductive Unary : ℝ → ℝ → Prop where
  | neg {x} : Unary x (-x)
  | sqrt {x} : 0 ≤ x → Unary x (Real.sqrt x)
  | fact {n : ℕ} : Unary n n.factorial
  | der {n : ℕ} : Unary n (numDerangements n)

inductive Binary : ℝ → ℝ → ℝ → Prop where
  | add {x y} : Binary x y (x+y)
  | sub {x y} : Binary x y (x-y)
  | mul {x y} : Binary x y (x*y)
  | div {x y} : y ≠ 0 → Binary x y (x/y)
  | pow {x y} : PowOK x y → Binary x y (|x|^y)

/-- The union of the ten single-digit conventions. For longer literals
we deliberately allow every real in the corresponding magnitude range. -/
def Allowed (i : ℕ) (x : ℝ) : Prop :=
  (i=1 ∧ ∃ d : ℕ, d ≤ 9 ∧ (x=d ∨ x=d/10 ∨ x=d/9)) ∨
  (2 ≤ i ∧ |x| < (10:ℝ)^i)

abbrev Expr := Build Allowed Unary Binary

variable {i : ℕ} {x : ℝ}

/-- The original puzzle embeds without changing any operation or cost. -/
theorem of_four (w : ThreeFours.Writes i x) : Expr i x := by
  induction w with
  | lit h =>
    apply Build.lit
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · left; refine ⟨rfl,4,by decide,?_⟩
      rcases h with rfl|rfl|rfl <;> norm_num
    · right; rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num [abs_of_nonneg]
    right; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [abs_of_nonneg]
  | neg _ a => exact a.unary .neg
  | sqrt _ h a => exact a.unary (.sqrt h)
  | fact _ a => exact a.unary .fact
  | der _ a => exact a.unary .der
  | add _ _ a b => exact a.binary b .add
  | sub _ _ a b => exact a.binary b .sub
  | mul _ _ a b => exact a.binary b .mul
  | div _ _ h a b => exact a.binary b (.div h)
  | pow _ _ h a b => exact a.binary b (.pow h)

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

end ThreeFours.Decimal
