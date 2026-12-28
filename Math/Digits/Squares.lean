import Math.Digits.Semigroup
/-! Mathematical identification of the support with OEIS A078137. -/
namespace ThreeFours.Quotient.Simple
set_option autoImplicit false
set_option maxHeartbeats 2400000
inductive Squares : ℕ → Prop
  | square (r : ℕ) (h : 2 ≤ r) : Squares (r^2)
  | add {a b} : Squares a → Squares b → Squares (a+b)

theorem sq_support {n : ℕ} (h : Squares n) : InS n := by
  induction h with
  | square r hr =>
    rcases Nat.even_or_odd r with ⟨k,e⟩|⟨k,e⟩
    · have h : 0 < k := by omega
      exact ⟨k*k,0,by simpa using Nat.mul_pos h h,by rw [e]; ring⟩
    have g : 2 ≤ k*k+k := by
      have : 1 ≤ k := by omega
      nlinarith
    refine ⟨k*k+k-2,1,by omega,?_⟩
    rw [e]
    have l := Nat.sub_add_cancel g
    nlinarith
  | add _ _ u v =>
    obtain ⟨i,j,p,e⟩ := u
    obtain ⟨a,b,l,g⟩ := v
    exact ⟨i+a,j+b,by omega,by omega⟩

theorem to_squares {n : ℕ} (h : InS n) : Squares n := by
  obtain ⟨a,b,h,rfl⟩ := h
  have four : Squares 4 := Squares.square 2 (by decide)
  have nine : Squares 9 := Squares.square 3 (by decide)
  induction b with
  | zero =>
    induction a with
    | zero => omega
    | succ a ih =>
      by_cases z : a=0
      · subst a; exact four
      rw [show 4*(a+1)+9*0 = 4*a+9*0+4 by omega]
      exact (ih (by omega)).add four
  | succ b ih =>
    by_cases z : a+b=0
    · obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := by omega
      exact nine
    rw [show 4*a+9*(b+1) = 4*a+9*b+9 by omega]
    exact (ih (by omega)).add nine

theorem A078137 (n : ℕ) : (∃ k, k ∈ costs Lit id n) ↔ Squares n :=
  (support n).trans ⟨to_squares,sq_support⟩

end ThreeFours.Quotient.Simple
