import Proofs.Expressions.Real.MinimumFor91.FinalSumContradiction

/-! Exclude both alternatives of the reduction and identify the exact minimum. -/
namespace ThreeFours.NinetyOne
open QDomain
set_option autoImplicit false

theorem no_cut (h : Cut 91) : False := by
  obtain ⟨k,s,Z,B,u,w,hb,g,e,f⟩ := products h
  rcases le_or_gt (p Z) 0 with l|l
  · exact no_product_of_nonpositive_valuation w l hb g e f
  exact Geo.no_final_sum (Geo.last_sum ⟨k,s,Z,B,u,w,l,hb,g,e,f⟩)

theorem no_common (h : Common) : False := by
  obtain ⟨k,d,X,Y,q,Q,Z,wx,wy,w,s,e⟩ := h
  rcases le_or_gt (p Z) 0 with l|l
  · exact Rad.no_shared_radical_of_nonpositive_valuation wx wy w l s e
  exact Geo.no_shared_radical_of_positive_valuation ⟨k,d,X,Y,q,Q,Z,wx,wy,w,l,s,e⟩

/-- No real expression with exactly three 4s represents 91. -/
theorem not_writable_with_three_fours : ¬Writes 3 (91:ℝ) :=
  fun w => (sharp w).elim no_cut no_common

/-- Four 4s are necessary and sufficient for 91. -/
theorem minimum_fours_eq_four : IsLeast {k : ℕ | Writes k (91:ℝ)} 4 :=
  cost_of_exclusions no_cut no_common

alias missing := not_writable_with_three_fours
alias cost := minimum_fours_eq_four

end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.missing
#print axioms ThreeFours.NinetyOne.cost
