import Proofs.Knuth.FromThree.Statement
import Proofs.Knuth.FromFour.Proof

namespace OMA.S_oeis_a139003
open Relation

/-- The two intermediate paths are also used to classify starting values. -/
theorem five_to_four : ReflTransGen Step 5 4 :=
  (fact 5).trans ((block 120 7 35 (by decide)).trans (block 35 6 4 (by decide)))

theorem six_to_four : ReflTransGen Step 6 4 :=
  (block 6 2 5 (by decide)).trans five_to_four

/-- Reach 4 from 3 by the explicit path through 6 and 5. -/
theorem three_to_four : ReflTransGen Step 3 4 :=
  (fact 3).trans six_to_four

/-- Every positive integer is reachable from a single 3. -/
theorem main : ∀ n : ℕ, 0 < n → Relation.ReflTransGen Step 3 n := by
  intro n hn
  exact three_to_four.trans (from_four (Knuth.integer_universal n hn))

end OMA.S_oeis_a139003

namespace Proofs.Knuth.FromThree

theorem proof : Statement := OMA.S_oeis_a139003.main

end Proofs.Knuth.FromThree

/-- Factorial and integer square root reach every positive integer from 3. -/
alias Knuth.reachable_from_three := OMA.S_oeis_a139003.main
