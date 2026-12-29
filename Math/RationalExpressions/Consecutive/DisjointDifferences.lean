import Mathlib

/-! Sharp bounds for products of differences of distinct consecutive inputs. -/
set_option autoImplicit false

namespace RationalExpressions

/-- Choose `r` ordered pairs from the shifts `0, …, k-1` without reusing any shift.
Each pair contributes the positive difference `(x + right i) - (x + left i)`. -/
structure DisjointDifferences (k r : ℕ) where
  left : Fin r ↪ Fin k
  right : Fin r ↪ Fin k
  lt : ∀ i, left i < right i
  separate : ∀ i j, left i ≠ right j

namespace DisjointDifferences
open Finset
variable {k r : ℕ}

/-- The common input cancels in each difference. -/
def length (D : DisjointDifferences k r) (i : Fin r) : ℕ :=
  (D.right i).val - (D.left i).val

def product (D : DisjointDifferences k r) : ℕ :=
  ∏ i, D.length i

theorem length_pos (D : DisjointDifferences k r) (i : Fin r) : 0 < D.length i :=
  Nat.sub_pos_of_lt (D.lt i)

theorem shift_sub (D : DisjointDifferences k r) (x : ℕ) (i : Fin r) :
    (x + (D.right i).val) - (x + (D.left i).val) = D.length i :=
  Nat.add_sub_add_left _ _ _

/-- Each pair occupies two distinct shifts. -/
theorem two_mul_le (D : DisjointDifferences k r) : 2*r ≤ k := by
  have disj : Disjoint (univ.map D.left) (univ.map D.right) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, he⟩ := mem_map.mp hy
    exact D.separate i j he.symm
  have h := card_le_univ (univ.map D.left ∪ univ.map D.right)
  simpa [card_union_of_disjoint disj, two_mul] using h

private def indices (f : Fin r ↪ Fin k) : Fin r ↪ ℤ :=
  ⟨fun i => (f i).val, Int.ofNat_injective.comp (Fin.val_injective.comp f.injective)⟩

/-- The sum of the lengths is maximized by subtracting the first `r` indices
from the last `r` indices. -/
theorem sum_le (D : DisjointDifferences k r) :
    ∑ i, D.length i ≤ r * (k - r) := by
  have hi := sum_le_sum_range (s := univ.map (indices D.right)) (c := (k : ℤ) - 1) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    change ((D.right i).val : ℤ) ≤ _
    omega)
  have lo := sum_range_le_sum (s := univ.map (indices D.left)) (c := 0) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact Int.natCast_nonneg _)
  simp only [sum_map, card_map, card_univ, Fintype.card_fin, zero_add] at hi lo
  suffices (∑ i, (D.length i : ℤ)) ≤ (r : ℤ) * ((k - r : ℕ) : ℤ) by exact_mod_cast this
  calc
    _ = ∑ i, (indices D.right i - indices D.left i) := by
      exact sum_congr rfl fun i _ => Nat.cast_sub (D.lt i).le
    _ ≤ (∑ i ∈ range r, ((k : ℤ) - 1 - i)) - ∑ i ∈ range r, (i : ℤ) := by
      rw [sum_sub_distrib]
      exact sub_le_sub hi lo
    _ ≤ ∑ _i ∈ range r, ((k - r : ℕ) : ℤ) := by
      rw [← sum_range_reflect (fun i => (i : ℤ)) r, ← sum_sub_distrib]
      refine sum_le_sum fun i hi' => ?_
      have := mem_range.mp hi'
      omega
    _ = _ := by simp

/-- The geometric mean of the lengths is at most `k - r`. -/
theorem product_le (D : DisjointDifferences k r) :
    D.product ≤ (k - r)^r := by
  by_cases hr : r = 0
  · subst r
    simp [product]
  have hr' : 0 < (r : ℝ) := by positivity
  have gm := Real.geom_mean_le_arith_mean univ (fun _ => 1) (fun i => (D.length i : ℝ))
    (by intros; exact zero_le_one) (by simpa using hr') (by intros; positivity)
  simp only [Real.rpow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at gm
  have avg : (∑ i, (D.length i : ℝ)) / r ≤ ((k - r : ℕ) : ℝ) := by
    rw [div_le_iff₀ hr', mul_comm]
    exact_mod_cast D.sum_le
  have bound := pow_le_pow_left₀ (by positivity) (gm.trans avg) r
  rw [Real.rpow_inv_natCast_pow (by positivity) hr] at bound
  unfold product
  exact_mod_cast bound

/-- Match the smallest `r` shifts to the largest `r` shifts in increasing order. -/
def parallel (h : 2*r ≤ k) : DisjointDifferences k r where
  left := ⟨fun i => ⟨i.val, by omega⟩, fun _ _ he => Fin.ext (congrArg (fun x : Fin k => x.val) he)⟩
  right := ⟨fun i => ⟨i.val + (k-r), by omega⟩, by
    intro i j he
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg Fin.val he)⟩
  lt := by
    intro i
    change i.val < i.val + (k-r)
    omega
  separate := by
    intro i j he
    have e : i.val = j.val + (k-r) := congrArg Fin.val he
    omega

@[simp] theorem parallel_length (h : 2*r ≤ k) (i : Fin r) :
    (parallel h).length i = k - r := by
  change i.val + (k-r) - i.val = k - r
  omega

@[simp] theorem parallel_product (h : 2*r ≤ k) :
    (parallel h).product = (k - r)^r := by
  simp [product]

/-- The exact maximum for `r` disjoint differences among `k` consecutive inputs. -/
theorem isGreatest_product (h : 2*r ≤ k) :
    IsGreatest (Set.range (product (k := k) (r := r))) ((k - r)^r) := by
  refine ⟨⟨parallel h, parallel_product h⟩, ?_⟩
  rintro _ ⟨D, rfl⟩
  exact D.product_le

end DisjointDifferences
end RationalExpressions
