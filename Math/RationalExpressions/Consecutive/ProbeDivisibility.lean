import Mathlib

/-! Divisibility at several negative offsets of a polynomial with an integer root.
The product bound follows by subtracting two shifted copies of a shorter
window, without factoring any integer. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive
open Finset Polynomial
open scoped Nat

variable {x j k M V : ℕ} {S : Finset ℕ} {H : ℤ[X]}

/-- The product of the gcds on a window of length n+1 divides M times n!.
In the induction step, deleting each endpoint in turn gives divisibility
of both M n! (x+n+1) and M n! x. Their difference is M (n+1)!. -/
theorem prod_gcd_add_dvd (x M n : ℕ) :
    (∏ i ∈ range (n+1), Nat.gcd (x+i) M) ∣ M * (n)! := by
  induction n generalizing x with
  | zero => simpa using Nat.gcd_dvd_right x M
  | succ n ih =>
    let P := ∏ i ∈ range (n+1+1), Nat.gcd (x+i) M
    have right : P ∣ M * (n)! * (x+(n+1)) := by
      unfold P
      rw [prod_range_succ]
      exact Nat.mul_dvd_mul (ih x) (Nat.gcd_dvd_left _ _)
    have left : P ∣ M * (n)! * x := by
      unfold P
      rw [prod_range_succ']
      simpa only [add_zero, add_assoc, add_comm 1] using
        Nat.mul_dvd_mul (ih (x+1)) (Nat.gcd_dvd_left x M)
    have diff := Nat.dvd_sub right left
    rw [← Nat.mul_sub, Nat.add_sub_cancel_left] at diff
    rw [Nat.factorial_succ, mul_comm (n+1), ← mul_assoc]
    exact diff

/-- Each selected translate may have its own divisor of the common modulus. -/
theorem prod_probe_gcd_dvd (x : ℕ) {v : ℕ → ℕ} (hS : S ⊆ range k)
    (hv : ∀ i ∈ S, v i ∣ M) :
    (∏ i ∈ S, Nat.gcd (x+i) (v i)) ∣ M * (k-1)! := by
  have sub : S ⊆ range (k-1+1) := hS.trans (range_mono (by omega))
  exact dvd_trans (prod_dvd_prod_of_dvd _ (fun i => Nat.gcd (x+i) M)
    fun i hi => Nat.gcd_dvd_gcd_of_dvd_right _ (hv i hi))
    (dvd_trans (prod_dvd_prod_of_subset _ _ _ sub) (prod_gcd_add_dvd x M (k-1)))

theorem prod_probe_gcd_le (x : ℕ) {v : ℕ → ℕ} (hS : S ⊆ range k)
    (hv : ∀ i ∈ S, v i ∣ (k-1)!) :
    (∏ i ∈ S, Nat.gcd (x+i) (v i)) ≤ ((k-1)!)^2 := by
  rw [sq]
  exact Nat.le_of_dvd (by positivity) (prod_probe_gcd_dvd x hS hv)

/-- A product of distances from one offset to any other selected offsets
divides the factorial for the whole window. -/
theorem prod_dist_dvd_factorial (hj : j < k) (hS : S ⊆ range k) (hne : j ∉ S) :
    (∏ i ∈ S, Nat.dist i j) ∣ (k-1)! := by
  let f (i : ℕ) := if i = j then 1 else Nat.dist i j
  have left : ∏ i ∈ range j, f i = (j)! := by
    rw [← prod_range_reflect, Nat.factorial_eq_prod_range_add_one]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show f (j-1-i) = Nat.dist (j-1-i) j by simp [f, show j-1-i ≠ j by omega],
      Nat.dist_eq_sub_of_le (by omega)]
    omega
  have right : ∏ i ∈ range (k-1-j+1), f (j+i) = (k-1-j)! := by
    rw [prod_range_succ']
    simp only [add_zero, show f j = 1 by simp [f], mul_one]
    rw [Nat.factorial_eq_prod_range_add_one]
    refine prod_congr rfl fun i _ => ?_
    rw [show f (j+(i+1)) = Nat.dist (j+(i+1)) j by simp [f], Nat.dist_comm,
      Nat.dist_eq_sub_of_le (by omega)]
    omega
  have full : ∏ i ∈ range k, f i = (j)! * (k-1-j)! := by
    conv_lhs => rw [show k = j+(k-1-j+1) by omega]
    rw [prod_range_add, left, right]
  have same : ∏ i ∈ S, Nat.dist i j = ∏ i ∈ S, f i := by
    refine prod_congr rfl fun i hi => ?_
    simp [f, show i ≠ j from fun e => hne (e ▸ hi)]
  rw [same]
  refine dvd_trans (prod_dvd_prod_of_subset _ _ f hS) ?_
  rw [full]
  exact Nat.factorial_mul_factorial_dvd_factorial (by omega)

/-- A root at x gives divisibility by x+j at the probe -j. -/
theorem translate_dvd_probe (j : ℕ) (hroot : H.eval (x : ℤ) = 0) :
    x+j ∣ (H.eval (-(j : ℤ))).natAbs := by
  have h := Polynomial.sub_dvd_eval_sub (x : ℤ) (-(j : ℤ)) H
  rw [hroot, zero_sub, dvd_neg, sub_neg_eq_add, ← Nat.cast_add] at h
  exact Int.natCast_dvd.mp h

/-- Cancel the known divisor at the probe at the cost of a single gcd. -/
theorem translate_dvd_gcd_mul_probe (hroot : H.eval (x : ℤ) = 0)
    (hV : V ∣ (H.eval (-(j : ℤ))).natAbs) :
    x+j ∣ Nat.gcd (x+j) V * ((H.eval (-(j : ℤ))).natAbs / V) := by
  rw [← Nat.mul_div_assoc _ hV]
  apply Nat.dvd_div_of_mul_dvd
  rw [mul_comm V, ← Nat.gcd_mul_lcm]
  exact Nat.mul_dvd_mul_left _ (Nat.lcm_dvd (translate_dvd_probe j hroot) hV)

theorem translate_le_gcd_mul_probe (hroot : H.eval (x : ℤ) = 0)
    (hne : H.eval (-(j : ℤ)) ≠ 0) (hV : V ∣ (H.eval (-(j : ℤ))).natAbs) :
    x+j ≤ Nat.gcd (x+j) V * ((H.eval (-(j : ℤ))).natAbs / V) := by
  have hpos := Int.natAbs_pos.mpr hne
  have hv := Nat.pos_of_dvd_of_pos hV hpos
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hv)
    (Nat.div_pos (Nat.le_of_dvd hpos hV) hv)) (translate_dvd_gcd_mul_probe hroot hV)

/-- Some nonzero probe has a small gcd. Taking the cardinality power
expresses the geometric-mean estimate entirely in natural numbers. -/
theorem exists_small_probe {v : ℕ → ℕ} (hroot : H.eval (x : ℤ) = 0)
    (hS : S ⊆ range k) (hs : S.Nonempty)
    (hne : ∀ i ∈ S, H.eval (-(i : ℤ)) ≠ 0)
    (hv : ∀ i ∈ S, v i ∣ (H.eval (-(i : ℤ))).natAbs)
    (hfac : ∀ i ∈ S, v i ∣ (k-1)!) :
    ∃ j ∈ S, (x+j)^S.card ≤ ((k-1)!)^2 * ((H.eval (-(j : ℤ))).natAbs / v j)^S.card := by
  let g (i : ℕ) := Nat.gcd (x+i) (v i)
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image g hs
  have bound : g j ^ S.card ≤ ((k-1)!)^2 := by
    rw [← prod_const]
    exact le_trans (prod_le_prod hmin) (prod_probe_gcd_le x hS hfac)
  refine ⟨j, hj, ?_⟩
  have h := Nat.pow_le_pow_left (translate_le_gcd_mul_probe hroot (hne j hj) (hv j hj)) S.card
  rw [mul_pow] at h
  exact h.trans (Nat.mul_le_mul_right _ bound)

end RationalExpressions.Consecutive
