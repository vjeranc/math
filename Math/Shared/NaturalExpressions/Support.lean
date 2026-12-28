import Math.Shared.NaturalExpressions.Increasing

/-! Generating the whole of ℕ from a small literal, independently of prices. -/
namespace ThreeFours.Quotient.Letters
set_option autoImplicit false

variable {L : ℕ → ℕ → Prop} {s n x y k : ℕ}

def Lit (L : ℕ → ℕ → Prop) : Set ℕ := {x | ∃ k, L x k}
def Made (L : ℕ → ℕ → Prop) (n : ℕ) := ∃ k, k ∈ costs L id n

theorem literal (h : x ∈ Lit L) : Made L x := by
  obtain ⟨i,u⟩ := h
  exact ⟨i,.atom _ _ u,rfl⟩

theorem plus (h : Made L x) (g : Made L y) : Made L (x+y) := by
  obtain ⟨i,a,rfl⟩ := h
  obtain ⟨j,b,rfl⟩ := g
  exact ⟨_,.add a b,rfl⟩

theorem tiny (h : s ∈ Lit L) (hs : s ≤ 3) (n : ℕ) : Made L n := by
  obtain ⟨j,g⟩ := h
  have one : Made L 1 := ⟨j,sound (.low g ⟨hs,.inl le_rfl⟩)⟩
  induction n with
  | zero => exact ⟨j,sound (.low g ⟨hs,.inl (by decide)⟩)⟩
  | succ n ih => exact plus ih one

/-- An increasing derivation below four must start with a literal below four. -/
theorem Rise.small_literal (w : Rise L n k) (h : n < 4) : ∃ s ∈ Lit L, s ≤ 3 := by
  induction w with
  | lit g => exact ⟨_,⟨_,g⟩,by omega⟩
  | low g l => exact ⟨_,⟨_,g⟩,l.1⟩
  | fact hx _ _ =>
    have := (show 4 ≤ (3:ℕ).factorial by decide).trans (Nat.factorial_le hx)
    omega
  | der hx _ _ => have := der_grows hx; omega
  | add _ _ _ _ ih _ => exact ih (by omega)
  | mul hx hy _ _ ih _ =>
    exact ih (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) h)
  | pow hx hy _ _ ih _ =>
    exact ih (lt_of_le_of_lt (Nat.le_pow (by omega)) h)

end ThreeFours.Quotient.Letters
