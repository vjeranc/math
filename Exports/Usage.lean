import Proofs
import OpenProblems

/-!
Check which public results depend on the replayed proof. An import alone
is insufficient evidence of a dependency. Follow constants in the types
and bodies of project declarations up to the boundary of the export.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let schanuel := ``OAI.NumberTheory.Transcendence.schanuel
  let mut graph : Std.HashMap Name (Array Name) := {}
  let mut exports : Std.HashSet Name := {}
  let mut roots : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `VerifiedSchanuel then
      for info in data.constants do
        exports := exports.insert info.name
    unless (`Math).isPrefixOf mod || (`Proofs).isPrefixOf mod ||
        (`OpenProblems).isPrefixOf mod do continue
    if let .str parent "Proof" := mod then
      roots := roots.push parent
    for info in data.constants do
      graph := graph.insert info.name info.getUsedConstantsAsSet.toArray
  unless exports.contains schanuel do
    throwError "Expected the Schanuel theorem from VerifiedSchanuel"
  for (decl, ds) in graph do
    for d in ds do
      if exports.contains d && d != schanuel then
        throwError "Unlisted external declaration {d} used by {decl}"
  let mut rows : Array String := #[]
  for parent in roots.qsort (fun a b => a.toString < b.toString) do
    let mut stack := [parent ++ `proof]
    let mut seen : Std.HashSet Name := {}
    while let u :: rest := stack do
      stack := rest
      if seen.contains u then continue
      seen := seen.insert u
      if let some ds := graph[u]? then
        stack := ds.toList ++ stack
    unless seen.contains schanuel do continue
    let folder := parent.toString.replace "." "/"
    let single := if seen.contains ``ThreeFours.Schanuel.transcendental_rpow then "Yes" else "No"
    let nested := if seen.contains ``ThreeFours.Schanuel.scaled_tower then "Yes" else "No"
    rows := rows.push s!"| [{parent.getString!}](../{folder}/README.md) | {single} | {nested} |"
  let table := String.intercalate "\n" (["| Result | Single power | Nested power |",
    "|---|---|---|"] ++ rows.toList)
  let guide ← IO.FS.readFile "Exports/README.md"
  let expected := (guide.splitOn "<!-- usage -->").map String.trimAscii
  unless expected.length == 3 && expected[1]!.toString == table do
    throwError "Update the rows between the usage markers in Exports/README.md\n{table}"
  logInfo m!"Schanuel occurs in {rows.size} of {roots.size} public proofs. The export index agrees."
