import Math

/-! Reject extra axiom dependencies throughout the main library, including helper theorems. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Math).isPrefixOf mod do continue
    for info in data.constants do
      match info with
      | .axiomInfo ax => throwError "Unexpected axiom {ax.name} in {mod}"
      | .thmInfo thm =>
        for ax in ← collectAxioms thm.name do
          unless permitted.contains ax do
            throwError "{mod} theorem {thm.name} depends on {ax}"
        checked := checked + 1
      | _ => pure ()
  if checked = 0 then throwError "No Math theorems found"
  logInfo m!"Checked the axiom dependencies of {checked} theorems in Math"

/- Check that the topic imports still expose the advertised conclusions. -/
example (n : ℕ) (hn : 0 < n) : OMA.S_oeis_a242465.Reachable (n : ℝ) :=
  OMA.S_oeis_a242465.main n hn

open OMA.S_oeis_a139003 in
example (a : ℕ) : (∀ n : ℕ, 0 < n → Relation.ReflTransGen Step a n) ↔ 3 ≤ a :=
  universal_iff a

example (n : ℕ) (hn : 0 < n) : RelaxedCollatz.Reaches n 1 :=
  RelaxedCollatz.reach_one n hn

example (n : ℕ) : RelaxedCollatz.Reaches 1 n ↔ ¬3 ∣ n :=
  RelaxedCollatz.from_one_iff

example (n : ℕ) (hn : 1 ≤ n) : InverseCollatz.ReachesOne n :=
  InverseCollatz.a109732 n hn

example (n : ℕ) (hn : 0 < n) : InverseCollatz.ReducesToOne n :=
  InverseCollatz.a261414 n hn

open ThreeFours.Quotient.Letters.Variety in
example (S : Finset ℕ) : preserves S ↔ ({3,4,5,7,8} : Finset ℕ) ⊆ S :=
  classification S

open ThreeFours in
example : ∀ b : ℕ, ∃ n > b, ¬ Writes 3 (n : ℝ) :=
  infinitely_many_missing

open ThreeFours in
example : IsLeast {k : ℕ | Writes k (91 : ℝ)} 4 :=
  NinetyOne.cost

open ThreeFours in
example : IsLeast {n : ℕ | 0 < n ∧ ¬Writes 3 (n : ℝ)} 91 :=
  NinetyOne.first_missing

open ThreeFours.Batch.Lookup in
example : targets.length = 2944 ∧ targets.Nodup := ⟨count.1, count.2.1⟩
