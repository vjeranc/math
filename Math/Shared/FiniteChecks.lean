/-! Check a large finite list in smaller pieces. Each application of
`List.forall_mem_of_halves` doubles the number of goals. Closing them
with `all_goals decide +kernel` lets the kernel release intermediate
reductions between checks. The split depth affects resource use only. -/

universe u

/-- Prove a predicate on a list by checking both halves independently.
The second half includes the middle element if the length is odd. -/
theorem List.forall_mem_of_halves {α : Type u} {xs : List α} {P : α → Prop}
    (first : ∀ x ∈ xs.take (xs.length / 2), P x)
    (last : ∀ x ∈ xs.drop (xs.length / 2), P x) : ∀ x ∈ xs, P x := by
  intro x hx
  rw [← List.take_append_drop (xs.length / 2) xs, List.mem_append] at hx
  exact hx.elim (first x) (last x)
