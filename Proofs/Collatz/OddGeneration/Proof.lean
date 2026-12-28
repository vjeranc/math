-- Adapted from @vjeranc, Left to Solve PR 368316, with the odd-coordinate corollary.
-- See ../../../Math/Collatz/LICENSE and ../../../Math/Collatz/NOTICE.
import Proofs.Collatz.OddGeneration.Statement
import Math.Shared.CollatzStaircase

namespace InverseCollatz

/-- View the positive half of the signed staircase walk as a path in ℕ. -/
theorem positive_walk {a b : ℤ} (h : Stair.Walk a b) (ha : 0 < a) :
    Relation.ReflTransGen Step a.toNat b.toNat := by
  induction h with
  | refl => exact .refl
  | @tail c d h hs ih =>
    have hv := (Stair.sign h).1 ha
    apply ih.tail
    rcases hs with hs | hs
    · exact Or.inl ⟨⟨d.toNat,by omega⟩,by omega⟩
    exact Or.inr (by omega)

/-- Van der Poorten's conjecture in natural coordinates. -/
theorem a109732 (n : ℕ) (hn : 1 ≤ n) : ReachesOne n := by
  have h : Stair.Walk n 1 :=
    Stair.join (Or.inl ⟨by omega,by decide⟩) (by decide)
      (fun _ => Stair.closed) (fun _ _ => Stair.cases_ok) Stair.init
  simpa [ReachesOne] using positive_walk h (by omega)

theorem all_odd (m : ℕ) (hm : Odd m) : Generated m := by
  obtain ⟨k,hk⟩ := hm
  have g := generate (a109732 (k+1) (by omega)).reduces (by omega)
  rwa [show 2*(k+1)-1 = m by omega] at g

end InverseCollatz

theorem Proofs.Collatz.OddGeneration.proof : Proofs.Collatz.OddGeneration.Statement :=
  ⟨InverseCollatz.a109732, InverseCollatz.all_odd⟩

/-- Every positive input admits a path to 1 under the inverse moves. -/
alias InverseCollatz.reaches_one := InverseCollatz.a109732
