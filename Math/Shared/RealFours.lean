import Mathlib

set_option autoImplicit false

/-!
Real semantics for the three-4s puzzle. Indexing the derivation by the
digit count makes copying a subexpression cost its digits a second time.
-/

namespace ThreeFours

/-- Literal decimal notation, with an optional repeating last block of 4s. -/
def Literal (digits : ℕ) (x : ℝ) : Prop :=
  (digits = 1 ∧ (x = 4 ∨ x = 2/5 ∨ x = 4/9)) ∨
  (digits = 2 ∧ (x = 44 ∨ x = 22/5 ∨ x = 11/25 ∨ x = 40/9 ∨ x = 4/9)) ∨
  (digits = 3 ∧ (x = 444 ∨ x = 222/5 ∨ x = 111/25 ∨ x = 111/250 ∨
    x = 400/9 ∨ x = 40/9 ∨ x = 4/9))

/-- The real domain of exponentiation. We allow 0^0 = 1. -/
def PowOK (x y : ℝ) : Prop :=
  0 < x ∨ (x = 0 ∧ 0 ≤ y) ∨
    (x < 0 ∧ ∃ (m : ℤ) (n : ℕ), Odd n ∧ y = (m : ℝ) / n)

/-- A finite derivation using exactly the indicated number of 4s.
Unary sign changes are free, so for a negative base with odd denominator
we can take the magnitude of the real power and supply the sign separately. -/
inductive Writes : ℕ → ℝ → Prop where
  | lit {i x} : Literal i x → Writes i x
  | neg {i x} : Writes i x → Writes i (-x)
  | sqrt {i x} : Writes i x → 0 ≤ x → Writes i (Real.sqrt x)
  | fact {i} {n : ℕ} : Writes i (n : ℝ) → Writes i (n.factorial : ℝ)
  | der {i} {n : ℕ} : Writes i (n : ℝ) → Writes i (numDerangements n : ℝ)
  | add {i j x y} : Writes i x → Writes j y → Writes (i+j) (x+y)
  | sub {i j x y} : Writes i x → Writes j y → Writes (i+j) (x-y)
  | mul {i j x y} : Writes i x → Writes j y → Writes (i+j) (x*y)
  | div {i j x y} : Writes i x → Writes j y → y ≠ 0 → Writes (i+j) (x/y)
  | pow {i j x y} : Writes i x → Writes j y → PowOK x y → Writes (i+j) (|x|^y)

theorem Writes.positive {k x} (h : Writes k x) : 0 < k := by
  induction h with
  | lit h => unfold Literal at h; omega
  | _ => omega

def Universal : Prop := ∀ n : ℕ, 0 < n → Writes 3 n

def InfinitelyManyMissing : Prop := ∀ bound : ℕ, ∃ n > bound, ¬ Writes 3 n

theorem InfinitelyManyMissing.not_universal (h : InfinitelyManyMissing) : ¬ Universal := by
  obtain ⟨n,hn,hw⟩ := h 0
  exact fun hall => hw (hall n hn)

theorem four : Writes 1 4 := .lit (Or.inl ⟨rfl, Or.inl rfl⟩)

end ThreeFours
