import Proofs.Expressions.Real.MinimumTable.Statement
import Proofs.Expressions.Real.MinimumTable.BatchMinima
import Proofs.Expressions.Real.MinimumFor91.Proof
import Math.FourCountBounds.Examples

namespace ThreeFours.Batch.Lookup
set_option autoImplicit false
set_option maxHeartbeats 6000000
theorem zero : Minimum 0 1 :=
  ⟨Examples.upper1 0 (by decide +kernel),fun _ w => w.positive⟩
theorem ninetyOne : Minimum 91 4 := by
  simpa [Minimum] using NinetyOne.cost

theorem sound : Sound index := by
  have start : Sound empty := by
    intro n
    simp [read,empty,Array.getElem?_replicate]
    split <;> simp
  have one : ∀ n ∈ 0::entries1, Minimum n 1 := by
    intro n h
    rcases List.mem_cons.mp h with rfl|u
    · exact zero
    exact checked1 _ u
  exact (((start.fill_ok one).fill_ok checked2).fill_ok checked3).fill_ok
    (by simpa using ninetyOne)

theorem count :
    targets.length = 2944 ∧ targets.Nodup ∧ ∀ n ∈ targets, n ≤ 2000000 := by
  let small := 91 :: 0 :: (entries1 ++ entries2)
  have short : small.length = 181 ∧ small.Nodup ∧ ∀ n ∈ small, n ≤ 2000000 := by
    unfold small
    decide +kernel
  change (small ++ entries3).length = _ ∧ (small ++ entries3).Nodup ∧
    ∀ n ∈ small ++ entries3, n ≤ 2000000
  refine ⟨by rw [List.length_append, short.1, exactThreeList.1], ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨short.2.1, exactThreeList.2.1, ?_⟩
    intro n h j hj eq
    subst j
    have m := checked3 n hj
    simp only [small, List.mem_cons, List.mem_append] at h
    rcases h with rfl | rfl | h | h
    · exact absurd (m.unique ninetyOne) (by decide)
    · exact absurd (m.unique zero) (by decide)
    · exact absurd (m.unique (checked1 _ h)) (by decide)
    · exact absurd (m.unique (checked2 _ h)) (by decide)
  · intro n h
    rcases List.mem_append.mp h with h | h
    · exact short.2.2 n h
    exact (exactThreeList.2.2 n h).2.1

/-- A nonzero answer is returned exactly on the certified list of targets. -/
theorem domain (n : ℕ) : read index n ≠ 0 ↔ n ∈ targets := by
  by_cases h : n ≤ 2000000
  · have b : n < empty.size := by simp [empty]; omega
    unfold index
    rw [found (by decide) (by simpa),found (by decide) (by simpa),
      found (by decide) (by simpa), found (by decide) b]
    have z : read empty n = 0 := by
      have t : n < 2000001 := by omega
      simp [read,empty,t]
    simp [z, targets, or_comm, or_left_comm, or_assoc]
  have b : index.size ≤ n := by simp [index, empty]; omega
  have z : read index n = 0 := by simp [read, Array.getElem?_eq_none b]
  have ne : n ∉ targets := fun h' => h (count.2.2 _ h')
  simp [ne,z]

/-- Read the certified minimum directly, using membership in the target list. -/
theorem minimum_of_mem_targets {n : ℕ} (h : n ∈ targets) : Minimum n (read index n) :=
  sound n ((domain n).mpr h)

#print axioms count
#print axioms sound
#print axioms domain
end ThreeFours.Batch.Lookup

namespace Proofs.Expressions.Real.MinimumTable
open ThreeFours.Batch ThreeFours.Batch.Lookup

theorem proof : Statement :=
  ⟨sound, domain, count.1, count.2.1, exactThreeList.1, checked3⟩

end Proofs.Expressions.Real.MinimumTable
