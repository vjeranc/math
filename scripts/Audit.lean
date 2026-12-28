import Proofs
import OpenProblems

/-! Reject extra axiom dependencies throughout the library and proofs, including helper theorems. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut results : Nat := 0
  let mut conditional : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let library := (`Math).isPrefixOf mod
    let solved := (`Proofs).isPrefixOf mod
    let research := (`OpenProblems).isPrefixOf mod
    unless library || solved || research do continue
    -- Only completed proofs can depend on other completed proofs or Schanuel.
    -- Open problems never feed back into the library, results or statements.
    for dep in data.imports do
      let standalone := mod.getString! == "Statement"
      if ((!solved || standalone) &&
          ((`Proofs).isPrefixOf dep.module || dep.module == `VerifiedSchanuel)) ||
          ((!research || standalone) && (`OpenProblems).isPrefixOf dep.module) then
        throwError "{mod} has an unexpected dependency on {dep.module}"
    if let .str parent "Proof" := mod then
      let thmName := parent ++ `proof
      let statement := parent ++ `Statement
      let some (.thmInfo thm) := env.find? thmName
        | throwError "Missing theorem {thmName}"
      let target := mkConst statement (thm.levelParams.map Level.param)
      if research then
        unless thm.type.isForall && thm.type.getForallBody == target do
          throwError "Expected {thmName} to prove {statement} conditionally"
        conditional := conditional + 1
      else
        unless thm.type == target do
          throwError "Expected {thmName} to prove {statement}"
        results := results + 1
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
  if results = 0 then throwError "No proof directories imported"
  if conditional = 0 then throwError "No open problems imported"
  for ax in ← collectAxioms ``OAI.NumberTheory.Transcendence.schanuel do
    unless permitted.contains ax do
      throwError "The replayed Schanuel theorem depends on {ax}"
  logInfo m!"Checked {results} complete and {conditional} conditional proof interfaces, {checked} theorems and Schanuel"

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

open OpenProblems.FixedRTRT in
example : Statement ↔ ReturnTimes := statement_iff_returnTimes

open OpenProblems.FixedRTRT Forests.Tree in
example : (∀ k ≥ 5, rList (A k) ≠ A k) → Statement := proof
