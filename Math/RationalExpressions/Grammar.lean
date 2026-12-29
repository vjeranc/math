import Math.Shared.Graded
import Mathlib

/-! A rational grammar with exactly k copies of one operand and four binary rules. -/
set_option autoImplicit false
namespace RationalExpressions

def Operation (x y t : ℚ) : Prop :=
  t = x+y ∨ t = x-y ∨ t = x*y ∨ (y ≠ 0 ∧ t = x/y)

abbrev Writes (b : ℕ) :=
  ThreeFours.Graded.Build (fun k (x : ℚ) => k = 1 ∧ x = b) (fun _ _ => False) Operation

variable {b k : ℕ} {x : ℚ}

theorem Writes.positive (h : Writes b k x) : 0 < k := by
  induction h with
  | lit h => exact h.1.symm ▸ Nat.zero_lt_one
  | unary _ h => contradiction
  | binary _ _ _ a _ => omega

theorem writes_one : Writes b 1 x ↔ x = b := by
  refine ⟨?_, fun h => .lit ⟨rfl, h⟩⟩
  intro w
  generalize he : 1 = k at w
  cases w with
  | lit h => exact h.2
  | unary _ h => contradiction
  | binary l r _ =>
    have := Writes.positive l
    have := Writes.positive r
    omega

theorem writes_split : Writes b (k+2) x ↔ ∃ i : Fin (k+1), ∃ y z,
    Writes b (i.val+1) y ∧ Writes b (k-i.val+1) z ∧ Operation y z x := by
  constructor
  · intro w
    generalize he : k+2 = m at w
    cases w with
    | lit h => have := h.1; omega
    | unary _ h => contradiction
    | @binary i j y z _ l r op =>
      have := Writes.positive l
      have := Writes.positive r
      refine ⟨⟨i-1, by omega⟩, y, z, ?_, ?_, op⟩
      · simpa only [show i-1+1 = i by omega] using l
      · simpa only [show k-(i-1)+1 = j by omega] using r
  · rintro ⟨i, y, z, l, r, op⟩
    rw [show k+2 = i.val+1+(k-i.val+1) by omega]
    exact .binary l r op

/-- A numerator budget with a factor of B in reserve for the denominator.
Independent inputs may have different budgets. -/
def FractionHeight (B u : ℤ) (x : ℚ) : Prop :=
  ∃ a d : ℤ, d ≠ 0 ∧ x = a / (d : ℚ) ∧ |a| ≤ u ∧ B * |d| ≤ u

/-- An arithmetic operation multiplies the budgets of its operands. -/
theorem FractionHeight.combine {B u v : ℤ} (hb : 2 ≤ B) {y z : ℚ}
    (l : FractionHeight B u x) (r : FractionHeight B v y) (op : Operation x y z) :
    FractionHeight B (u*v) z := by
  obtain ⟨a, d, hd, rfl, ha, hd'⟩ := l
  obtain ⟨c, e, he, rfl, hc, he'⟩ := r
  have hb' : 0 ≤ B := by omega
  have hu := (abs_nonneg _).trans ha
  have hv := (abs_nonneg _).trans hc
  have esmall : |e| ≤ v := by nlinarith [abs_nonneg e]
  have de : B * |d*e| ≤ u*v := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul hd' esmall (abs_nonneg _) (by positivity)
  have dc : B * |d*c| ≤ u*v := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul hd' hc (abs_nonneg _) (by positivity)
  have ae : B * |a*e| ≤ u*v := by
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul ha he' (by positivity) (by positivity)
  have sum : |a*e| + |d*c| ≤ u*v := by
    nlinarith [abs_nonneg (a*e), abs_nonneg (d*c)]
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he
  rcases op with rfl | rfl | rfl | ⟨hn,rfl⟩
  · refine ⟨a*e+d*c, d*e, mul_ne_zero hd he, ?_, (abs_add_le ..).trans sum, de⟩
    push_cast
    exact div_add_div _ _ hdq heq
  · refine ⟨a*e-d*c, d*e, mul_ne_zero hd he, ?_, (abs_sub ..).trans sum, de⟩
    push_cast
    exact div_sub_div _ _ hdq heq
  · refine ⟨a*c, d*e, mul_ne_zero hd he, ?_, ?_, de⟩
    · push_cast
      exact div_mul_div_comm ..
    rw [abs_mul]
    exact mul_le_mul ha hc (abs_nonneg _) (by positivity)
  · have cn : c ≠ 0 := by intro h; simp [h] at hn
    refine ⟨a*e, d*c, mul_ne_zero hd cn, ?_, by nlinarith [abs_nonneg (a*e)], dc⟩
    push_cast
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div]

theorem FractionHeight.nat_le {B u : ℤ} {m : ℕ} (h : FractionHeight B u m) :
    (m : ℤ) ≤ u := by
  obtain ⟨a,d,hd,e,ha,_⟩ := h
  have eq : (m : ℤ)*d = a := by
    have := (eq_div_iff (by exact_mod_cast hd : (d : ℚ) ≠ 0)).mp e
    exact_mod_cast this
  rw [← eq, abs_mul, Int.abs_natCast] at ha
  have hd' : 1 ≤ |d| := by have := abs_pos.mpr hd; omega
  nlinarith

/-- With one repeated operand every leaf has the same budget. -/
abbrev Height (B : ℤ) (k : ℕ) (x : ℚ) := FractionHeight B (B^k) x

theorem Writes.height (h : Writes b k x) {B : ℕ} (hb : b ≤ B) (hB : 2 ≤ B) :
    Height B k x := by
  induction h with
  | lit h =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨b, 1, one_ne_zero, by simp, ?_, by simp⟩
    simpa using (Int.ofNat_le.mpr hb)
  | unary _ h => contradiction
  | binary _ _ op l r =>
    unfold Height
    rw [pow_add]
    exact FractionHeight.combine (by exact_mod_cast hB) l r op

theorem Writes.bound {m : ℕ} (h : Writes b k m) {B : ℕ} (hb : b ≤ B) (hB : 2 ≤ B) :
    m ≤ B^k := by
  exact_mod_cast (h.height hb hB).nat_le

end RationalExpressions
