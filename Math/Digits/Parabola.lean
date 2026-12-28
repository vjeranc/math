import Math.Shared.NaturalExpressions.Specialize
namespace ThreeFours.Quotient.Letters.Specialize
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {x y k : ℕ}

def pair (x y : ℕ) (i : Fin 2) := if i.val=0 then x else y

theorem single {P : Poly 2} (h : Form k P) (hk : k=1) (x y : ℕ) :
    eval (pair x y) P = x ∨ eval (pair x y) P = y := by
  cases h with
  | var r => rw [eval_X]; unfold pair; split <;> simp
  | add u v | mul u v => have := pos u; have := pos v; omega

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
