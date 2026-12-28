import Math.Shared.NaturalExpressions.Tree

namespace ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {L M : ℕ → ℕ → Prop} {k : ℕ}

def used : {j : ℕ} → Tree L j → Finset ℕ
  | _,.atom a _ _ => {a}
  | _,.der t | _,.fact t => used t
  | _,.add a b | _,.mul a b | _,.pow a b => used a ∪ used b

/-- Replace each leaf by any expression of the same value and charge. -/
theorem subst_leaves (B : Finset ℕ) (e : Tree L k)
    (f : ∀ a j, a ∈ used e → L a j → ∃ t : Tree M j, run id t=a ∧ used t ⊆ B) :
    ∃ t : Tree M k, run id t=run id e ∧ used t ⊆ B := by
  induction e with
  | atom a j h => exact f a j (by simp [used]) h
  | fact _ h =>
    obtain ⟨a,u,w⟩ := h f
    exact ⟨.fact a,by simp only [run,u],w⟩
  | der _ h =>
    obtain ⟨a,u,w⟩ := h f
    exact ⟨.der a,by simp only [run,u],w⟩
  | add _ _ h g =>
    obtain ⟨a,u,w⟩ := h (fun x j hx => f x j (Finset.mem_union.mpr (.inl hx)))
    obtain ⟨b,v,z⟩ := g (fun x j hx => f x j (Finset.mem_union.mpr (.inr hx)))
    exact ⟨.add a b,by simp only [run,u,v],Finset.union_subset w z⟩
  | mul _ _ h g =>
    obtain ⟨a,u,w⟩ := h (fun x j hx => f x j (Finset.mem_union.mpr (.inl hx)))
    obtain ⟨b,v,z⟩ := g (fun x j hx => f x j (Finset.mem_union.mpr (.inr hx)))
    exact ⟨.mul a b,by simp only [run,u,v],Finset.union_subset w z⟩
  | pow _ _ h g =>
    obtain ⟨a,u,w⟩ := h (fun x j hx => f x j (Finset.mem_union.mpr (.inl hx)))
    obtain ⟨b,v,z⟩ := g (fun x j hx => f x j (Finset.mem_union.mpr (.inr hx)))
    exact ⟨.pow a b,by simp only [run,u,v],Finset.union_subset w z⟩

end ThreeFours.Quotient.Letters.Variety
