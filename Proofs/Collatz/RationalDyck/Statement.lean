import Math.Collatz.Relaxed

/-! A rational Dyck word uses U as the north step and D as the east step.
The coordinates of a prefix are its counts of D and U, in that order. -/
namespace RelaxedCollatz.Dyck

inductive Move where
  | U
  | D
  deriving DecidableEq, Repr

open Move

/-- A word that is legal from x and ends at y. A D step requires exact halving. -/
inductive Run : ℕ → List Move → ℕ → Prop where
  | nil (x) : Run x [] x
  | up {x w y} : Run (3*x+1) w y → Run x (U :: w) y
  | down {x w y} : Run x w y → Run (2*x) (D :: w) y

/-- Strictly above the segment joining the endpoints, except at the endpoints. -/
def Strict (w : List Move) : Prop :=
  ∀ p s : List Move, w = p ++ s → p ≠ [] → s ≠ [] →
    w.count U * p.count D < w.count D * p.count U

end RelaxedCollatz.Dyck

open RelaxedCollatz.Dyck RelaxedCollatz.Dyck.Move

/-- Even with coprime counts and an arbitrary lower bound on both counts,
there are strict rational Dyck words between all admissible endpoints. -/
def Proofs.Collatz.RationalDyck.Statement : Prop :=
  ∀ x y N : ℕ, 0 < x → 0 < y → ¬ 3 ∣ y →
    ∃ w : List Move, Run x w y ∧ N < w.count U ∧ N < w.count D ∧
      Nat.Coprime (w.count U) (w.count D) ∧ Strict w
