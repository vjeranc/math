import Proofs.Collatz.RationalDyck.Geometry

/-! Rotations are compared as formal words. A new starting position may
be illegal for the original input. The two statistics are distinct. -/
namespace RelaxedCollatz.Dyck
open Move

/-- Number of cells, one per D preceding a U. -/
def cells : List Move → ℕ
  | [] => 0
  | U :: w => cells w
  | D :: w => cells w + w.count U

/-- Twice the sum of cell weights 2^i 3^j, with zero-based columns and rows. -/
def twiceWeight : List Move → ℕ
  | [] => 0
  | U :: w => twiceWeight w
  | D :: w => 2 * twiceWeight w + (3 ^ w.count U - 1)

/-- The given starting position uniquely minimizes the statistic. -/
def LeastRotation (f : List Move → ℕ) (w : List Move) : Prop :=
  ∀ p s : List Move, w = p ++ s → p ≠ [] → s ≠ [] → f (p ++ s) < f (s ++ p)

variable {w p s : List Move}

lemma cells_append (p s : List Move) :
    cells (p ++ s) = cells p + cells s + p.count D * s.count U := by
  induction p with
  | nil => simp [cells]
  | cons m p ih => cases m <;> simp [cells, ih]; ring

theorem strict_iff_least_cells : Strict w ↔ LeastRotation cells w := by
  unfold Strict LeastRotation
  constructor <;> intro H p s e hp hs <;> specialize H p s e hp hs <;> subst w <;>
    simp only [List.count_append, cells_append] at * <;> nlinarith only [H]

theorem Run.weight_eq {x y : ℕ} (r : Run x w y) :
    3 ^ w.count U * (2*x+1) + twiceWeight w = 2 * 2 ^ w.count D * y + 1 := by
  induction r with
  | nil => simp [twiceWeight]
  | up _ ih =>
    simp only [twiceWeight, List.count_cons_self, List.count_cons_of_ne (by decide : U ≠ D),
      pow_succ]
    nlinarith only [ih]
  | @down x w y _ ih =>
    simp only [twiceWeight, List.count_cons_self, List.count_cons_of_ne (by decide : D ≠ U),
      pow_succ]
    have h := Nat.sub_add_cancel (show 1 ≤ 3 ^ w.count U from Nat.one_le_pow _ _ (by decide))
    nlinarith only [ih,h]

/-- The cross rectangle in an arbitrary concatenation, without assuming
that either part is a legal path. -/
lemma cross (p s : List Move) :
    2 ^ p.count D * 3 ^ s.count U + 1 ≤ twiceWeight (p ++ s) + 2 ^ p.count D + 3 ^ s.count U := by
  induction p with
  | nil => simp
  | cons m p ih =>
    cases m with
    | U => simpa [twiceWeight] using ih
    | D =>
      simp only [List.cons_append, List.count_cons_self, twiceWeight, List.count_append,
        pow_add, pow_succ]
      have h : 0 < (3:ℕ)^p.count U := by positivity
      have h' := Nat.sub_add_cancel (show 1 ≤ 3^p.count U * 3^s.count U from by
        exact Nat.mul_pos h (by positivity))
      nlinarith only [ih,h',Nat.mul_le_mul_right (3^s.count U) (show 1 ≤ 3^p.count U from h)]

private lemma grid_bound (p s : List Move) (hd : 0 < p.count D) (hu : 0 < s.count U) :
    2 ^ p.count D * 3 ^ s.count U ≤ 3 * twiceWeight (p ++ s) := by
  have h₂ : 2 ≤ 2 ^ p.count D :=
    pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ p.count D from hd)
  have h₃ : 3 ≤ 3 ^ s.count U :=
    pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) (show 1 ≤ s.count U from hu)
  nlinarith only [cross p s, Nat.mul_le_mul_right (3 ^ s.count U) h₂,
    Nat.mul_le_mul_left (2 ^ p.count D) h₃]

/-- The small-weight condition selects the unique rotation of least weight. -/
theorem least_weight (hw : Strict w) (hu : 3 * twiceWeight w < 3 ^ w.count U)
    (hd : 3 * twiceWeight w < 2 ^ w.count D) : LeastRotation twiceWeight w := by
  rintro p s rfl hp hs
  have hh := hw p s rfl hp hs
  simp only [List.count_append, pow_add] at hu hd hh
  have h : 0 < p.count U * s.count D := by nlinarith only [hh, Nat.zero_le (p.count D*s.count U)]
  have hp' := pos_of_mul_pos_left h (Nat.zero_le _)
  have hs' := pos_of_mul_pos_right h (Nat.zero_le _)
  have lower := grid_bound s p hs' hp'
  by_cases h₁ : p.count D = 0
  · rw [h₁, pow_zero, one_mul] at hd
    have := Nat.mul_le_mul_left (2 ^ s.count D) (show 1 ≤ 3 ^ p.count U from by
      exact show 0 < (3:ℕ)^p.count U by positivity)
    omega
  by_cases h₂ : s.count U = 0
  · rw [h₂, pow_zero, mul_one] at hu
    have := Nat.mul_le_mul_right (3 ^ p.count U) (show 1 ≤ 2 ^ s.count D from by
      exact show 0 < (2:ℕ)^s.count D by positivity)
    omega
  have upper := grid_bound p s (by omega) (by omega)
  have smaller := (Nat.mul_lt_mul_right (by positivity : 0 < (3:ℕ)^s.count U)).mp
    (upper.trans_lt hu)
  have := Nat.mul_lt_mul_of_pos_left smaller (by positivity : 0 < (2:ℕ)^s.count D)
  rw [mul_comm (2 ^ p.count D)] at hd
  omega

end RelaxedCollatz.Dyck
