import Math.FourCountBounds.BatchUpper

/-! The first batches of certified witnesses cover the positive integers up to
100 except 91. Multiplication by a one-four expression for 1 pads shorter witnesses. -/
namespace ThreeFours.Coverage
open Batch Tape

private def targets :=
  part1_0 ++ (part2_0 ++ part2_1) ++ (part3_0 ++ part3_1 ++ part3_2)

private theorem witnesses : Upper 3 targets := by
  have one : Upper 3 part1_0 := fun n h => pad (up_part1_0 n h) (by decide)
  have two : Upper 3 (part2_0 ++ part2_1) :=
    fun n h => pad ((up_part2_0.join up_part2_1) n h) (by decide)
  exact (one.join two).join ((up_part3_0.join up_part3_1).join up_part3_2)

private theorem covered : ∀ i : Fin 101, 1 ≤ i.val → i.val ≠ 91 → i.val ∈ targets := by
  decide +kernel

theorem first_hundred (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 100) (skip : n ≠ 91) :
    Writes 3 n :=
  witnesses n (covered ⟨n, Nat.lt_succ_of_le hi⟩ lo skip)

end ThreeFours.Coverage

#print axioms ThreeFours.Coverage.first_hundred
