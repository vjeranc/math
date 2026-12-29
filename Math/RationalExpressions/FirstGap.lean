import Math.RationalExpressions.Spectrum

/-! Initial coverage of the positive integers by a fixed rational expression
spectrum, characterized by forward differences and polynomial divisibility. -/

set_option autoImplicit false
namespace RationalExpressions
open Polynomial
open scoped Classical
noncomputable section

/-- After an initial run of zeros the forward difference equals the next value. -/
theorem fwdDiff_eq_of_initial_zeros {G : Type*} [AddCommGroup G]
    (f : ℕ → G) (x j : ℕ) (hz : ∀ i < j, f (x + i) = 0) :
    (fwdDiff 1)^[j] f x = f (x + j) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have left := ih x (fun i hi => hz i (by omega))
    have right := ih (x+1) (fun i hi => by
      rw [show x+1+i = x+(i+1) by omega]
      exact hz (i+1) (by omega))
    rw [Function.iterate_succ_apply']
    change (fwdDiff 1)^[j] f (x+1) - (fwdDiff 1)^[j] f x = _
    rw [right, left, hz j (by omega), sub_zero]
    congr 1
    omega

/-- The order of the first nonzero difference is the index of the first
nonzero sample. Neither the function nor its differences need be polynomial. -/
theorem isLeast_fwdDiff {G : Type*} [AddCommGroup G] {f : ℕ → G} {x j : ℕ}
    (h : IsLeast {i | f (x+i) ≠ 0} j) :
    IsLeast {i | (fwdDiff 1)^[i] f x ≠ 0} j := by
  have hz (i : ℕ) (hi : i < j) : f (x+i) = 0 := by
    by_contra hn
    exact (Nat.not_le.mpr hi) (h.2 hn)
  constructor
  · change (fwdDiff 1)^[j] f x ≠ 0
    rw [fwdDiff_eq_of_initial_zeros f x j hz]
    exact h.1
  · intro i hi
    by_contra! hlt
    exact hi ((fwdDiff_eq_of_initial_zeros f x i
      (fun l hl => hz l (hl.trans hlt))).trans (hz i hlt))

theorem exists_gap_index (b k : ℕ) : ∃ j : ℕ, ¬ Writes b k ((1+j : ℕ) : ℚ) := by
  refine ⟨(max 2 b)^k, fun h => ?_⟩
  have := h.bound (le_max_right 2 b) (le_max_left 2 b)
  omega

/-- The first missing positive integer, indexed from 1. -/
def firstGap (b k : ℕ) : ℕ := 1 + Nat.find (exists_gap_index b k)

theorem firstGap_isLeast (b k : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ ¬ Writes b k n} (firstGap b k) := by
  unfold firstGap
  refine ⟨⟨by omega, Nat.find_spec (exists_gap_index b k)⟩, ?_⟩
  rintro n ⟨hn, hw⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact Nat.add_le_add_left (Nat.find_min' (exists_gap_index b k) hw) 1

/-- The order-j forward difference of the spectrum polynomial evaluated at 1. -/
def spectrumDifference (b k j : ℕ) : ℚ :=
  (fwdDiff 1)^[j] (fun n : ℕ => eval (n : ℚ) (spectrum b k)) 1

theorem spectrumDifference_isLeast (b k : ℕ) :
    IsLeast {j | spectrumDifference b k j ≠ 0} (Nat.find (exists_gap_index b k)) := by
  apply isLeast_fwdDiff (f := fun n : ℕ => eval (n : ℚ) (spectrum b k)) (x := 1)
  simp only [ne_eq, (spectrum_spec b k).test]
  exact ⟨Nat.find_spec _, fun _ h => Nat.find_min' _ h⟩

theorem exists_nonzero_spectrumDifference (b k : ℕ) :
    ∃ j, spectrumDifference b k j ≠ 0 :=
  ⟨_, (spectrumDifference_isLeast b k).1⟩

/-- The first positive hole is one plus the least order with nonzero
forward difference at 1. This includes the empty layer and the operand 0. -/
theorem firstGap_eq_one_add_find (b k : ℕ) :
    firstGap b k = 1 + Nat.find (exists_nonzero_spectrumDifference b k) := by
  have h := spectrumDifference_isLeast b k
  exact congrArg (1 + ·) (le_antisymm (h.2 (Nat.find_spec _)) (Nat.find_min' _ h.1))

/-- The whole prefix 1 through j is covered exactly when its grid divides
the spectrum. The empty prefix gives the unit polynomial. -/
theorem positive_grid_dvd_iff (b k j : ℕ) :
    (∏ i ∈ Finset.Icc 1 j, (X - C (i : ℚ))) ∣ spectrum b k ↔ j < firstGap b k := by
  have gap := firstGap_isLeast b k
  constructor
  · intro hd
    by_contra! le
    have mem : firstGap b k ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨gap.1.1, le⟩
    have fac := (Finset.dvd_prod_of_mem (fun i : ℕ => X - C (i : ℚ)) mem).trans hd
    exact gap.1.2 (((spectrum_spec b k).test _).mp (dvd_iff_isRoot.mp fac))
  · intro hj
    refine Finset.prod_dvd_of_coprime (fun i _ l _ ne => ?_) fun i hi => ?_
    · exact pairwise_coprime_X_sub_C (Nat.cast_injective (R := ℚ)) ne
    obtain ⟨hi, hij⟩ := Finset.mem_Icc.mp hi
    apply dvd_iff_isRoot.mpr
    apply ((spectrum_spec b k).test _).mpr
    by_contra hw
    exact (not_le_of_gt (lt_of_le_of_lt hij hj)) (gap.2 ⟨hi, hw⟩)

/-- The gap has its intended minimality and is determined by the first
nonzero forward difference of the spectrum at 1. -/
def GapFormula (b k m : ℕ) : Prop :=
  IsLeast {x : ℕ | 0 < x ∧ ¬ Writes b k x} m ∧
  m = 1 + Nat.find (exists_nonzero_spectrumDifference b k)

theorem gap_formula (b k : ℕ) : GapFormula b k (firstGap b k) :=
  ⟨firstGap_isLeast b k, firstGap_eq_one_add_find b k⟩

end
end RationalExpressions
