-- Adapted from @vjeranc, lefttosolve2/open-math-agents PR 368327, Apache 2.0.
import Math.Shared.CollatzStaircase.Transitions

/-! Construct a closed set of staircase states. A cell holds all 864
residue pairs as bits of one natural number. Each update can only clear
bits. The kernel checks the resulting candidate separately. -/

namespace Stair.Construction

def cell (r s : Nat) : Nat := (r - 182) * 104 + (s - 182)

/-- Start with every state. Delete a state if some offset in the finite
base range maps to it but has no staircase representation. -/
def initial : Array Nat := Id.run do
  let mut table := Array.replicate (52 * 104) full
  for i in [:8] do
    for j in [:11] do
      for x in [low i j:high i j] do
        let u := Stair.code 3 (x * 11^i)
        let v := Stair.code 2 (x * 41^(j+1))
        if u < 16 && v < 54 && !search i j (x+1) (i+j) then
          let r := seek 3 (3^i) x 7 182
          let s := seek 2 (2^(j+1)) x 7 182
          let keep := full ^^^ (1 <<< (54*u + v))
          table := table.modify (cell r s) (· &&& keep)
  return table

/-- All 104 cells in a row read the same snapshot of the table. -/
def sweepRow (table : Array Nat) (r : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for s in [182:286] do
    let old := table[cell r s]!
    let next := old &&& supported (normalizeCell fun a b => table[cell a b]!) r s
    out := out.push next
  return out

/-- Perform one round of deletion. Independent rows can run in parallel. -/
def nextTable (table : Array Nat) : Array Nat :=
  let work := (Array.range 52).map fun i => Task.spawn fun _ => sweepRow table (182 + i)
  work.flatMap fun row => row.get

/-- At most one strict deletion per bit is possible, followed by one
unchanged pass. The loop exits as soon as the table stabilizes. -/
def buildTable : Array Nat := Id.run do
  let mut table := initial
  for _ in [:52*104*864 + 1] do
    let next := nextTable table
    if next == table then break
    table := next
  return table

/-- Pack each row as a single number for kernel reduction. -/
def rows : List Nat :=
  let table := buildTable
  (List.range 52).map fun r => pack 864 104 fun s => table[104*r + s]!

end Stair.Construction
