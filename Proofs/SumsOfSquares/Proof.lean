import Proofs.SumsOfSquares.Statement

namespace ThreeFours.Quotient.Simple
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {k : ℕ}

theorem necessary (e : Tree Lit k) : InS (run id e) := by
  have h : IsLeast (Letters.Lit Lit) 4 := by
    refine ⟨⟨1, .inl ⟨rfl,rfl⟩⟩, ?_⟩
    rintro a ⟨i,hi⟩
    unfold Lit at hi
    omega
  have hm : ∀ a ∈ Letters.Lit Lit, 4 ∣ a := by
    rintro a ⟨i,hi⟩
    unfold Lit at hi
    omega
  obtain ⟨hp,hc⟩ := (Letters.multiples h le_rfl hm _).mp ⟨k,e,rfl⟩
  rw [show numDerangements 4 = 9 by decide,AddSubmonoid.mem_closure_pair] at hc
  obtain ⟨a,b,he⟩ := hc
  simp only [smul_eq_mul] at he
  exact ⟨a,b,by omega,by omega⟩

theorem support (n : ℕ) : (∃ k, k ∈ costs Lit id n) ↔ InS n := by
  constructor
  · rintro ⟨k,e,rfl⟩
    exact necessary e
  rintro ⟨a,b,h,rfl⟩
  exact ⟨a+b,make a b h⟩

theorem missing (n : ℕ) : (¬∃ k, k ∈ costs Lit id n) ↔
    n ∈ [0,1,2,3,5,6,7,10,11,14,15,19,23] := by
  rw [support]
  by_cases h : 24 ≤ n
  · simp [big h]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro hn
    by_contra v
    apply hn
    exact ⟨n/4-2*(n%4),n%4,by omega,by omega⟩
  rintro v ⟨a,b,h,g⟩
  omega

theorem A078137 (n : ℕ) : (∃ k, k ∈ costs Lit id n) ↔ Squares n :=
  (support n).trans ⟨to_squares,sq_support⟩

end ThreeFours.Quotient.Simple

namespace Proofs.SumsOfSquares
open ThreeFours.Quotient.Simple

theorem proof : Statement := fun n => ⟨support n, A078137 n, missing n⟩

#print axioms proof
end Proofs.SumsOfSquares
