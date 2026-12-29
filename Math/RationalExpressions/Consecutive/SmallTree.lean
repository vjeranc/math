import Math.RationalExpressions.Consecutive.CoefficientBudget
import Math.RationalExpressions.Consecutive.Stabilization

/-! A subtree on at most half the labels has no exceptional zero or pole
past an explicit threshold. The proof uses integer coefficients in the
centered variable Y = X + m. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive
open Polynomial

namespace SmallTree

variable {m x : ℕ} {p q : ℚ[X]}

/-- A zero here is already a polynomial identity. -/
private def Stable (x : ℕ) (p : ℚ[X]) : Prop :=
  p.eval (x : ℚ) = 0 → p = 0

private theorem Stable.mul (hp : Stable x p) (hq : Stable x q) : Stable x (p*q) := by
  intro h
  rw [eval_mul, mul_eq_zero] at h
  exact mul_eq_zero.mpr (h.imp hp hq)

/-- If Y is larger than the budget, evaluation at Y cannot cancel a
nonzero constant coefficient. Divide by Y and repeat on the smaller degree. -/
private theorem _root_.RationalExpressions.Consecutive.Budget.stable
    {p : ℚ[X]} {a : ℕ} (hp : Budget m p a) (h : a < x+m) : Stable x p := by
  intro hz
  obtain ⟨z, q, b, hq, hb, eq⟩ := hp.split
  obtain ⟨w, hw⟩ := hq.integral x
  rw [eq, eval_add, eval_C, eval_mul, eval_add, eval_X, eval_C, hw] at hz
  have he : z + ((x : ℤ) + m) * w = 0 := by exact_mod_cast hz
  have wzero : w = 0 := by
    by_contra hn
    have le := Nat.le_mul_of_pos_right (x+m) (Int.natAbs_pos.mpr hn)
    have hzw := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left he)
    rw [Int.natAbs_neg, Int.natAbs_mul, ← Nat.cast_add, Int.natAbs_natCast] at hzw
    omega
  have zzero : z = 0 := by simp [wzero] at he; exact he
  rw [zzero, Int.cast_zero, map_zero, zero_add] at eq
  by_cases hn : q = 0
  · simp [eq, hn]
  have lt : q.natDegree < p.natDegree := by
    rw [eq, natDegree_mul (X_add_C_ne_zero _) hn, natDegree_X_add_C]
    omega
  have hqzero := hq.stable (by omega) (by simp [hw, wzero])
  simp [eq, hqzero]
termination_by p.natDegree

/-- Keep the extra common factors recording division failures outside the
two budgets. Each such factor has already passed the zero test. -/
private def Controlled (m x B : ℕ) (f : Fraction) : Prop :=
  ∃ (g p q : ℚ[X]) (a b : ℕ), Stable x g ∧
    f.num = g*p ∧ f.den = g*q ∧ Budget m p a ∧ Budget m q b ∧
    a ≤ B ∧ 2*b ≤ B

private theorem Controlled.combine {f g : Fraction} {A B : ℕ}
    (hf : Controlled m x A f) (hg : Controlled m x B g) (op : Op) (hB : B < x+m) :
    Controlled m x (A*B) (f.combine g op) := by
  obtain ⟨l, p, q, a, b, hl, fp, fq, hp, hq, ha, hb⟩ := hf
  obtain ⟨r, u, v, c, d, hr, gu, gv, hu, hv, hc, hd⟩ := hg
  have had : 2*(a*d) ≤ A*B := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul ha hd
  have hbc : 2*(b*c) ≤ A*B := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul hb hc
  have hbd : 2*(b*d) ≤ A*B := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul hb (by omega)
  cases op with
  | add =>
    refine ⟨_, _, _, _, _, hl.mul hr, ?_, ?_, (hp.mul hv).add (hq.mul hu),
      hq.mul hv, by omega, hbd⟩ <;> simp only [Fraction.combine, fp, fq, gu, gv] <;> ring
  | sub =>
    refine ⟨_, _, _, _, _, hl.mul hr, ?_, ?_, (hp.mul hv).sub (hq.mul hu),
      hq.mul hv, by omega, hbd⟩ <;> simp only [Fraction.combine, fp, fq, gu, gv] <;> ring
  | mul =>
    refine ⟨_, _, _, _, _, hl.mul hr, ?_, ?_, hp.mul hu, hq.mul hv, Nat.mul_le_mul ha hc, hbd⟩
      <;> simp only [Fraction.combine, fp, fq, gu, gv] <;> ring
  | div =>
    have hv' : Stable x v := hv.stable (by omega)
    refine ⟨_, _, _, _, _, (hl.mul hr).mul (hr.mul hv'), ?_, ?_, hp.mul hv, hq.mul hu,
      by omega, hbc⟩ <;> simp only [Fraction.combine, fp, fq, gu, gv] <;> ring

private theorem Controlled.stable {f : Fraction} {B : ℕ}
    (hf : Controlled m x B f) (h : B < x+m) : Stable x f.num ∧ Stable x f.den := by
  obtain ⟨g, p, q, a, b, hg, hp, hq, ha, hb, _, _⟩ := hf
  rw [hp, hq]
  exact ⟨hg.mul (ha.stable (by omega)), hg.mul (hb.stable (by omega))⟩

private theorem tree_bound {k : ℕ} (hk : 4 ≤ k) (hm : m = (k-1)/2) (e : Tree)
    (hlabel : ∀ i ∈ e.labels, i < k) (h : (k-m)^e.labels.length < x+m) :
    Controlled m x ((k-m)^e.labels.length) e.fraction := by
  induction e with
  | lit i =>
    have hi := hlabel i (by simp [Tree.labels])
    have unit : Stable x 1 := by simp [Stable]
    refine ⟨_, _, _, _, _, unit, ?_, ?_, (Budget.centered).add (.const ((i : ℤ)-m)),
      .const 1, ?_, ?_⟩
    · simp [Tree.fraction]
    · simp [Tree.fraction]
    · simp [Tree.labels]
      omega
    · simp [Tree.labels]; omega
  | bin op a b ih jh =>
    simp only [Tree.labels, List.length_append] at hlabel h
    have hpos : 0 < k-m := by omega
    have ha := lt_of_le_of_lt (Nat.pow_le_pow_right hpos (Nat.le_add_right _ _)) h
    have hb := lt_of_le_of_lt (Nat.pow_le_pow_right hpos (Nat.le_add_left _ _)) h
    rw [Tree.labels, List.length_append, pow_add, Tree.fraction]
    exact (ih (fun i hi => hlabel i (List.mem_append_left _ hi)) ha).combine
      (jh (fun i hi => hlabel i (List.mem_append_right _ hi)) hb) op hb

end SmallTree

/-- At most half the labels cannot create an exceptional zero or pole here.
A tree with a nonempty domain has a value, and if that value vanishes, its
numerator vanishes identically. -/
theorem Tree.small_value {k x : ℕ} {e : Tree} (hk : 4 ≤ k)
    (hx : (k-(k-1)/2)^(k/2) < x + (k-1)/2) (he : e.allowed k)
    (hsize : e.labels.length ≤ k/2) (hd : e.fraction.den ≠ 0) :
    ∃ v : ℚ, e.value x = some v ∧ (v = 0 → e.fraction.num = 0) := by
  have h := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < k-(k-1)/2) hsize) hx
  obtain ⟨hp, hq⟩ := (SmallTree.tree_bound hk rfl e he.2 h).stable h
  have hn : e.fraction.den.eval (x : ℚ) ≠ 0 := mt hq hd
  refine ⟨_, ?_, fun hz => hp ((div_eq_zero_iff.mp hz).resolve_right hn)⟩
  rw [← fraction_spec, Fraction.atInput, ite_eq_right hn]

end RationalExpressions.Consecutive
