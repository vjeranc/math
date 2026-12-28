import Math.Shared.CollatzStaircase.Table

/-! Inspect the cached staircase table, or replay the construction with
`lake env lean --run scripts/CollatzTable.lean --trace`. -/

open Stair

private def count (mask : Nat) : Nat := Id.run do
  let mut m := mask
  let mut n := 0
  while m != 0 do
    m := m &&& (m - 1)  -- remove the lowest set bit
    n := n + 1
  return n

private def total (table : Array Nat) : Nat :=
  table.foldl (fun n mask => n + count mask) 0

private def traceRounds (cached : Array Nat) : IO Unit := do
  let mut table := Construction.initial
  let mut kept := total table
  IO.println s!"After the base cases, {kept} states remain."
  for round in [1:52*104*864 + 2] do
    let next := Construction.nextTable table
    let mut removed := 0
    for i in [:table.size] do
      let old := table[i]!
      let new := next[i]!
      if old &&& new != new then
        throw <| IO.userError s!"Round {round} added a bit in cell {i}."
      removed := removed + count (old ^^^ new)
    kept := kept - removed
    IO.println s!"Round {round} removed {removed} and kept {kept}."
    if removed == 0 then
      unless next == cached do throw <| IO.userError "The rebuilt table differs from the cache."
      IO.println "The rebuilt table matches every cached cell."
      return
    table := next
  throw <| IO.userError "The table failed to stabilize."

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--trace"] do
    throw <| IO.userError "Usage: lake env lean --run scripts/CollatzTable.lean [--trace]"
  let cached := (Array.range (52*104)).map fun i => masks (182 + i/104) (182 + i%104)
  IO.println s!"{cached.size} cells with 864 bits each, {total cached} states retained."
  IO.println s!"Cell (182, 182) retains {count cached[0]!} states. Bit 0 is {cached[0]!.testBit 0}."
  if args == ["--trace"] then traceRounds cached
