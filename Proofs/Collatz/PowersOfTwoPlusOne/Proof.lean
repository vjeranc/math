-- Adapted from @vjeranc, Left to Solve PR 369115, using the A109732 proof.
-- See ../../../Math/Collatz/LICENSE and ../../../Math/Collatz/NOTICE.
import Proofs.Collatz.PowersOfTwoPlusOne.Statement
import Proofs.Collatz.OddGeneration.Proof

namespace InverseCollatz

theorem a261414 (n : ℕ) (hn : 0 < n) : ReducesToOne n :=
  (a109732 n hn).reduces

theorem power_plus_one (n : ℕ) (hn : 1 ≤ n) : Generated (2^n+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact all_odd _ ⟨2^k, by rw [pow_succ']⟩

end InverseCollatz

theorem Proofs.Collatz.PowersOfTwoPlusOne.proof : Proofs.Collatz.PowersOfTwoPlusOne.Statement :=
  ⟨InverseCollatz.a261414, InverseCollatz.power_plus_one⟩

/-- Every positive input has an inductive reduction to 1. -/
alias InverseCollatz.reduces_to_one := InverseCollatz.a261414
