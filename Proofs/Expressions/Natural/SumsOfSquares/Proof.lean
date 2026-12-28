import Proofs.Expressions.Natural.SumsOfSquares.Statement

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

/-- A natural expression over 4, 44 and 444 exists precisely for nonempty sums of 4 and 9. -/
theorem support (n : ℕ) : (∃ k, k ∈ costs Lit id n) ↔ InS n := by
  constructor
  · rintro ⟨k,e,rfl⟩
    exact necessary e
  rintro ⟨a,b,h,rfl⟩
  exact ⟨a+b,make a b h⟩

/-- The full list of unattainable natural targets includes zero and the twelve positive gaps. -/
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

/-- For these three literals, the represented integers are exactly the members of OEIS A078137. -/
theorem A078137 (n : ℕ) : (∃ k, k ∈ costs Lit id n) ↔ Squares n :=
  (support n).trans ⟨to_squares,sq_support⟩

end ThreeFours.Quotient.Simple

namespace Proofs.Expressions.Natural.SumsOfSquares
open ThreeFours.Quotient.Simple

open ThreeFours.Quotient

/-- The expression grammar realizes precisely the nonempty sums of squares of integers at least two. -/
theorem reachable_iff_sum_of_squares (n : ℕ) : Letters.Made Lit n ↔ Squares n :=
  A078137 n

/-- The positive gaps are the twelve terms of OEIS A078135. -/
theorem missing_positive_iff (n : ℕ) (hn : 0 < n) :
    ¬ Letters.Made Lit n ↔ n ∈ [1,2,3,5,6,7,10,11,14,15,19,23] := by
  simpa only [Letters.Made, List.mem_cons, hn.ne', false_or] using missing n

/-- Three equivalent descriptions via sums of 4 and 9, sums of squares and the gaps. -/
theorem proof : Statement := fun n => ⟨support n, reachable_iff_sum_of_squares n, missing n⟩

#print axioms proof

end Proofs.Expressions.Natural.SumsOfSquares
