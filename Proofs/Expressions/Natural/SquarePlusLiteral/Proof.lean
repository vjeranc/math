import Proofs.Expressions.Natural.SquarePlusLiteral.Statement

namespace ThreeFours.Quotient.Letters.Specialize
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {x y k : ℕ}

theorem mixed (hx : 4 ≤ x) (hy : 4 ≤ y) : x*y ≠ x*x+y := by
  rcases le_or_gt y x with h|h
  · nlinarith
  by_cases e : y=x+1
  · subst y; nlinarith
  have g : x+2 ≤ y := by omega
  nlinarith [Nat.mul_le_mul (show 2 ≤ x by omega) g]

theorem square (hx : 4 ≤ x) (hy : 4 ≤ y) : y*y ≠ x*x+y := by
  rcases le_or_gt y x with h|h
  · nlinarith
  have : x+1 ≤ y := by omega
  nlinarith

theorem few {P : Poly 2} (h : Form k P) (hk : k < 3)
    (hx : 4 ≤ x) (hy : 4 ≤ y) (he : eval (pair x y) P = x*x+y) :
    k=2 ∧ y=x*x := by
  cases h with
  | var r =>
    rcases single (.var r) rfl x y with a|a <;> rw [a] at he <;> nlinarith
  | add u v =>
    have := pos u
    have := pos v
    refine ⟨by omega,?_⟩
    rw [map_add] at he
    rcases single u (by omega) x y with a|a <;>
      rcases single v (by omega) x y with b|b <;> rw [a,b] at he <;> nlinarith
  | mul u v =>
    have := pos u
    have := pos v
    exfalso
    rw [map_mul] at he
    rcases single u (by omega) x y with a|a <;>
      rcases single v (by omega) x y with b|b <;> rw [a,b] at he
    · omega
    · exact mixed hx hy he
    · exact mixed hx hy (by rwa [Nat.mul_comm y x] at he)
    exact square hx hy he

/-- Below the derangement threshold, equality with y + y is the only way to save a literal. -/
theorem parabola (hx : 4 ≤ x) (hy : 4 ≤ y)
    (ht : x*x+y < numDerangements (min x y)) :
    IsLeast (costs (names (pair x y)) id (x*x+y)) (if y=x*x then 2 else 3) := by
  constructor
  · let a : Tree (names (pair x y)) 1 := .atom x 1 ⟨rfl,0,rfl⟩
    let b : Tree (names (pair x y)) 1 := .atom y 1 ⟨rfl,1,rfl⟩
    split
    · next h => exact ⟨.add b b,show y+y=x*x+y by omega⟩
    exact ⟨.add (.mul a a) b,rfl⟩
  rintro k ⟨e,he⟩
  by_cases h : k < 3
  · have u (i : Fin 2) : min x y ≤ pair x y i := by unfold pair; split <;> omega
    obtain ⟨P,hP,hE⟩ := (strip (by omega : 4 ≤ min x y) u e).2 (by rwa [he])
    obtain ⟨rfl,g⟩ := few hP h hx hy (hE.trans he)
    simp [g]
  split <;> omega

end ThreeFours.Quotient.Letters.Specialize

namespace Proofs.Expressions.Natural.SquarePlusLiteral
open ThreeFours.Quotient.Letters.Specialize

open ThreeFours.Quotient

/-- A two-literal expression for x²+y exists precisely on the parabola y=x²,
provided x and y are at least four and the target is below the first derangement. -/
theorem two_literals_iff_square (x y : ℕ) (hx : 4 ≤ x) (hy : 4 ≤ y)
    (ht : x*x+y < numDerangements (min x y)) :
    2 ∈ costs (names (pair x y)) id (x*x+y) ↔ y = x*x := by
  have h := parabola hx hy ht
  constructor
  · intro e
    have le := h.2 e
    split at le <;> omega
  · intro he
    simpa only [ite_eq_left he] using h.1

/-- The exact minimum is two on the parabola and three elsewhere under the hypotheses. -/
theorem proof : Statement := fun _ _ hx hy ht => parabola hx hy ht

#print axioms proof

end Proofs.Expressions.Natural.SquarePlusLiteral
