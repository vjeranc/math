import Math.Shared.NaturalExpressions.Tree

/-! Repricing expressions that use only the literals 4 and 7. -/
namespace ThreeFours.Quotient.Letters.Choice
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- Each occurrence of 4 costs p. Each occurrence of 7 costs q. -/
def L (p q x k : ℕ) := x=4 ∧ k=p ∨ x=7 ∧ k=q

variable {p q k : ℕ}

/-- Two projections evaluated on exactly the same tree. -/
theorem reprice (e : Tree (L p q) k) :
    ∃ i j : ℕ, k=i*p+j*q ∧
      (i+4*j) ∈ costs (L 1 4) id (run id e) ∧
      (4*i+j) ∈ costs (L 4 1) id (run id e) := by
  induction e with
  | atom x k h =>
    unfold L at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨1,0,by simp,⟨.atom 4 _ (.inl ⟨rfl,rfl⟩),rfl⟩,⟨.atom 4 _ (.inl ⟨rfl,rfl⟩),rfl⟩⟩
    exact ⟨0,1,by simp,⟨.atom 7 _ (.inr ⟨rfl,rfl⟩),rfl⟩,⟨.atom 7 _ (.inr ⟨rfl,rfl⟩),rfl⟩⟩
  | fact _ ih =>
    obtain ⟨i,j,h,⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    exact ⟨i,j,h,⟨.fact u,by simp only [run,hu]⟩,⟨.fact v,by simp only [run,hv]⟩⟩
  | der _ ih =>
    obtain ⟨i,j,h,⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    exact ⟨i,j,h,⟨.der u,by simp only [run,hu]⟩,⟨.der v,by simp only [run,hv]⟩⟩
  | add _ _ ih jh =>
    obtain ⟨i,j,h,⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    obtain ⟨l,m,g,⟨s,hs⟩,⟨t,ht⟩⟩ := jh
    refine ⟨i+l,j+m,by rw [h,g]; ring,?_,?_⟩
    · rw [show i+l+4*(j+m) = (i+4*j)+(l+4*m) by omega]
      exact ⟨.add u s,by simp only [run,hu,hs]⟩
    · rw [show 4*(i+l)+(j+m) = (4*i+j)+(4*l+m) by omega]
      exact ⟨.add v t,by simp only [run,hv,ht]⟩
  | mul _ _ ih jh =>
    obtain ⟨i,j,h,⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    obtain ⟨l,m,g,⟨s,hs⟩,⟨t,ht⟩⟩ := jh
    refine ⟨i+l,j+m,by rw [h,g]; ring,?_,?_⟩
    · rw [show i+l+4*(j+m) = (i+4*j)+(l+4*m) by omega]
      exact ⟨.mul u s,by simp only [run,hu,hs]⟩
    · rw [show 4*(i+l)+(j+m) = (4*i+j)+(4*l+m) by omega]
      exact ⟨.mul v t,by simp only [run,hv,ht]⟩
  | pow _ _ ih jh =>
    obtain ⟨i,j,h,⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    obtain ⟨l,m,g,⟨s,hs⟩,⟨t,ht⟩⟩ := jh
    refine ⟨i+l,j+m,by rw [h,g]; ring,?_,?_⟩
    · rw [show i+l+4*(j+m) = (i+4*j)+(l+4*m) by omega]
      exact ⟨.pow u s,by simp only [run,hu,hs]⟩
    · rw [show 4*(i+l)+(j+m) = (4*i+j)+(4*l+m) by omega]
      exact ⟨.pow v t,by simp only [run,hv,ht]⟩

theorem min_mem {s : Set ℕ} {u v : ℕ} (a : u ∈ s) (b : v ∈ s) : min u v ∈ s := by
  rcases le_total u v with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

end ThreeFours.Quotient.Letters.Choice
