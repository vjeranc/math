import Math.FourCountBounds.Minimum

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

@[simp] theorem size_fill (d : Array ℕ) (k : ℕ) (xs : List ℕ) :
    (fill d k xs).size = d.size := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    change (fill (d.setIfInBounds x k) k xs).size = _
    rw [ih,Array.size_setIfInBounds]

end ThreeFours.Batch.Lookup
