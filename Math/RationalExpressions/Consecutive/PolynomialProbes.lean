import Mathlib

/-! Simultaneous divisibility at polynomial probes. If H has an integral
root x, every G(x) divides the resultant of G and H. A second family
of resultants controls the overlap between these divisors. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive
open Polynomial Finset
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {M L : ℕ}

/-- A common multiple pays once. For each prime choose the value with
largest valuation. All remaining contributions appear in its gcd row. -/
theorem prod_dvd_of_gcd_rows {f : ι → ℕ} (hs : S.Nonempty)
    (hf : ∀ i ∈ S, f i ≠ 0) (hm : ∀ i ∈ S, f i ∣ M)
    (hl : ∀ i ∈ S, (∏ j ∈ S.erase i, Nat.gcd (f i) (f j)) ∣ L) :
    (∏ i ∈ S, f i) ∣ M * L := by
  by_cases hz : M * L = 0
  · rw [hz]; exact dvd_zero _
  obtain ⟨hm0,hl0⟩ := mul_ne_zero_iff.mp hz
  refine (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hf) hz).mp ?_
  intro p
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image (fun i => (f i).factorization p) hs
  have hdiv := (Nat.factorization_le_iff_dvd (hf i hi) hm0).mpr (hm i hi) p
  have hpos : ∀ j ∈ S.erase i, Nat.gcd (f i) (f j) ≠ 0 :=
    fun j _ => (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hf i hi))).ne'
  have hrow := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hpos) hl0).mpr (hl i hi) p
  rw [Nat.factorization_prod_apply hpos] at hrow
  rw [Nat.factorization_prod_apply hf,← add_sum_erase _ _ hi,
      Nat.factorization_mul hm0 hl0,Finsupp.add_apply]
  refine Nat.add_le_add hdiv (le_trans (le_of_eq ?_) hrow)
  refine sum_congr rfl fun j hj => ?_
  have hmem := mem_of_mem_erase hj
  rw [Nat.factorization_gcd (hf i hi) (hf j hmem)]
  exact (min_eq_right (hmax j hmem)).symm

variable {G H V W : ℤ[X]} {x : ℤ}

/-- An integral shared divisor of the evaluations divides the resultant,
even for nonlinear and nonmonic probes. -/
theorem gcd_eval_dvd_resultant (hG : G.natDegree ≠ 0) :
    Nat.gcd (G.eval x).natAbs (H.eval x).natAbs ∣ (G.resultant H).natAbs := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant G H le_rfl le_rfl (.inl hG)
  have heq := congrArg (eval x) he
  rw [eval_add,eval_mul,eval_mul,eval_C] at heq
  rw [← Int.natCast_dvd,← heq]
  exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) _)
    (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)

/-- If H reduces to V W modulo G, use only those two factors. -/
theorem eval_dvd_probe_product (hG : G.natDegree ≠ 0) (hx : H.eval x = 0)
    (hc : G ∣ H - V * W) :
    (G.eval x).natAbs ∣ (G.resultant V).natAbs * (G.resultant W).natAbs := by
  have hd := Polynomial.eval_dvd (x := x) hc
  rw [eval_sub,hx,zero_sub,dvd_neg] at hd
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant G (V*W) le_rfl
    (natDegree_mul_le) (.inl hG)
  rw [resultant_mul_right G V W _ le_rfl] at he
  have heq := congrArg (eval x) he
  rw [eval_add,eval_mul,eval_mul,eval_C] at heq
  rw [← Int.natAbs_mul,Int.natAbs_dvd_natAbs,← heq]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)

variable {g v w : ι → ℤ[X]}

/-- The product of probe values at a root divides a common multiple of
the local bounds times one common multiple of the overlap rows. -/
theorem polynomial_probes_dvd (hs : S.Nonempty) (hx : H.eval x = 0)
    (hg : ∀ i ∈ S, (g i).natDegree ≠ 0) (hn : ∀ i ∈ S, (g i).eval x ≠ 0)
    (hm : ∀ i ∈ S, ((g i).resultant H).natAbs ∣ M)
    (hl : ∀ i ∈ S, (∏ j ∈ S.erase i, ((g i).resultant (g j)).natAbs) ∣ L) :
    (∏ i ∈ S, ((g i).eval x).natAbs) ∣ M * L := by
  refine prod_dvd_of_gcd_rows hs (fun i hi => Int.natAbs_ne_zero.mpr (hn i hi)) ?_ ?_
  · intro i hi
    have h := gcd_eval_dvd_resultant (H := H) (x := x) (hg i hi)
    rw [hx,Int.natAbs_zero,Nat.gcd_zero_right] at h
    exact h.trans (hm i hi)
  · intro i hi
    exact dvd_trans (prod_dvd_prod_of_dvd _ _ fun _ _ =>
      gcd_eval_dvd_resultant (hg i hi)) (hl i hi)

/-- Shared factors of remainders can be paid for just once, while each
remaining factor contributes its own resultant. -/
theorem polynomial_probes_split (hs : S.Nonempty) (hx : H.eval x = 0)
    (hg : ∀ i ∈ S, (g i).natDegree ≠ 0) (hn : ∀ i ∈ S, (g i).eval x ≠ 0)
    (hc : ∀ i ∈ S, g i ∣ H - v i * w i)
    (hm : ∀ i ∈ S, ((g i).resultant (v i)).natAbs ∣ M)
    (hl : ∀ i ∈ S, (∏ j ∈ S.erase i, ((g i).resultant (g j)).natAbs) ∣ L) :
    (∏ i ∈ S, ((g i).eval x).natAbs) ∣
      (M * ∏ i ∈ S, ((g i).resultant (w i)).natAbs) * L := by
  refine prod_dvd_of_gcd_rows hs (fun i hi => Int.natAbs_ne_zero.mpr (hn i hi)) ?_ ?_
  · intro i hi
    exact (eval_dvd_probe_product (hg i hi) hx (hc i hi)).trans
      (Nat.mul_dvd_mul (hm i hi) (dvd_prod_of_mem _ hi))
  · intro i hi
    exact dvd_trans (prod_dvd_prod_of_dvd _ _ fun _ _ =>
      gcd_eval_dvd_resultant (hg i hi)) (hl i hi)

end RationalExpressions.Consecutive
