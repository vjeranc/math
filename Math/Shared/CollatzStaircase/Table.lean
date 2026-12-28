-- Adapted from @vjeranc, lefttosolve2/open-math-agents PR 368327, Apache 2.0.
import Math.Shared.CollatzStaircase.Construction

/-! Evaluate the search once during elaboration. The result is a list of
52 numerals in this module's compiled Lean environment. Nothing on disk
outside the Lean project supplies the table. -/

namespace Stair

set_option maxHeartbeats 0 in
private def packedRows : List Nat := eval% Construction.rows

def masks0 (r s : Nat) :=
  (packedRows.getD (r - 182) 0 >>> (864 * (s - 182))) &&& full

-- Expose numerical coordinates before lookup so kernel reduction can
-- share results across different paths to the same cell.
def masks (r s : Nat) : Nat := Nat.casesOn (r+1) 0 (fun i => Nat.casesOn (s+1) 0 (fun j => masks0 i j))

def raw0 (r s : Nat) := normalizeCell masks r s
def raw (r s : Nat) : Nat := Nat.casesOn (r+1) 0 (fun i => Nat.casesOn (s+1) 0 (fun j => raw0 i j))

def act := actUsing raw
def play := playUsing raw

def passes (r s : Nat) :=
  let m := masks r s
  (m &&& supported raw r s) == m

def checkRow (r : Nat) := allN (fun s => passes (r + 182) (s + 182)) 104

def testOne (i j x : Nat) :=
  let u := code 3 (x*11^i)
  let v := code 2 (x*41^(j+1))
  decide (16 ≤ u ∨ 54 ≤ v) || search i j (x+1) (i+j) ||
    !(masks (seek 3 (3^i) x 7 182) (seek 2 (2^(j+1)) x 7 182)).testBit (54*u + v)

def small (i j : Nat) :=
  allN (fun d => testOne i j (low i j + d)) (high i j - low i j)

end Stair
