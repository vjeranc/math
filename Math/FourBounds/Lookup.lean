import Math.NinetyOne.Result
import Math.FourBounds.BatchMinima
import Math.FourBounds.Examples
/-! An exact table at a fixed cutoff. Zero in a slot means unknown. -/
namespace ThreeFours.Batch.Lookup
set_option autoImplicit false
set_option maxHeartbeats 6000000
def read (d : Array ℕ) (n : ℕ) := d[n]?.getD 0
def Sound (d : Array ℕ) := ∀ n, read d n ≠ 0 → Minimum n (read d n)
def fill (d : Array ℕ) (k : ℕ) (xs : List ℕ) :=
  xs.foldl (fun a n => a.setIfInBounds n k) d

theorem Sound.fill_ok {d : Array ℕ} (h : Sound d) {k : ℕ} {xs : List ℕ}
    (f : ∀ n ∈ xs, Minimum n k) : Sound (fill d k xs) := by
  induction xs generalizing d with
  | nil => exact h
  | cons x xs ih =>
    apply ih _ (fun n hn => f _ (.tail _ hn))
    intro n
    unfold read
    rw [Array.getElem?_setIfInBounds]
    by_cases hn : x = n
    · subst x
      by_cases hl : n < d.size
      · simpa [hl] using (fun _ : k ≠ 0 => f n (.head _))
      simp [hl]
    simp only [hn, ↓reduceIte]
    exact h n

theorem found {d : Array ℕ} {k n : ℕ} (hk : k ≠ 0) (hn : n < d.size) (xs : List ℕ) :
    read (fill d k xs) n ≠ 0 ↔ n ∈ xs ∨ read d n ≠ 0 := by
  induction xs generalizing d with
  | nil => simp [fill]
  | cons x xs ih =>
    change read (fill (d.setIfInBounds x k) k xs) n ≠ 0 ↔ _
    rw [ih (by simpa)]
    by_cases e : x = n
    · subst x; simp [read,hn,hk]
    simp [read,e,Ne.symm e]

theorem zero : Minimum 0 1 :=
  ⟨Examples.upper1 0 (by decide +kernel),fun _ w => w.positive⟩
theorem ninetyOne : Minimum 91 4 := by
  simpa [Minimum] using NinetyOne.cost

def empty := Array.replicate 2000001 (0:ℕ)
def index := fill (fill (fill (fill empty 1 (0::entries1)) 2 entries2) 3 entries3) 4 [91]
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

@[simp] theorem size_fill (d : Array ℕ) (k : ℕ) (xs : List ℕ) :
    (fill d k xs).size = d.size := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    change (fill (d.setIfInBounds x k) k xs).size = _
    rw [ih,Array.size_setIfInBounds]

def targets := (91 :: 0 :: (entries1 ++ entries2)) ++ entries3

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

#print axioms count
#print axioms sound
#print axioms domain
end ThreeFours.Batch.Lookup
