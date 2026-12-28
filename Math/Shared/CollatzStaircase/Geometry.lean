-- Adapted from @vjeranc, lefttosolve2/open-math-agents PR 368327, Apache 2.0.
import Mathlib.Tactic.Eval

/-!
Construct the two geometric grids and the ranges used by the strip-removal
step of the signed staircase. All rounding and comparisons use integers.
The proof checks the resulting inequalities independently in `goodArc`.
-/
namespace Stair.Construction

/-- First index in [0, bound) satisfying a monotone test, or bound.
All uses below have bound at most 2^36. -/
private def lowerBound (bound : Nat) (test : Nat → Bool) : Nat := Id.run do
  let mut lo := 0
  let mut hi := bound
  for _ in [:37] do
    if lo == hi then break
    let mid := (lo + hi) / 2
    if test mid then hi := mid else lo := mid + 1
  return lo

/-- Round 10^10 times the k-th power of the 26th root of p to the
nearest integer. Compare with half-integer boundaries raised to power 26. -/
private def basePoint (p k : Nat) : Nat :=
  let target := (2 * 10^10)^26 * p^k
  lowerBound (2^36) fun n => decide (target < (2*n+1)^26)

def pack (width count : Nat) (entry : Nat → Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [:count] do
    acc := acc ||| (entry i <<< (width*i))
  return acc

/-- One complete period of grid endpoints, lowest index first. -/
def gridSeed (p : Nat) : Nat := pack 36 26 (basePoint p)

private def gridLimit (p : Nat) : Nat := if p == 3 then 234 else 286
private def gridTop (p : Nat) : Nat := if p == 3 then 312 else 416

/-- Extend the base points by exact scaling. Build the array once per
prime so that finding the ranges only needs lookups and products. -/
private def endpoints (p : Nat) : Array Nat := Id.run do
  let seed := gridSeed p
  let mut out := #[]
  for i in [:(gridTop p + 1)] do
    let base := (seed >>> (36 * (i % 26))) % (2^36)
    out := out.push (base * p^(i/26))
  return out

/-- Removing a strip sends x to (x-a)/q. In the first coordinate
u = x/a this gives (u-1)/q. In the second coordinate v it gives
v * (u-1)/u. Bound both images at the endpoints of the input cell.

For v a shift by 26 indices multiplies both sides of each comparison by
q, so one period suffices. The two shifts bound the low and high ends
uniformly over that period. -/
private def arcEntry (p : Nat) (a b : Array Nat) (r : Nat) : Nat :=
  let q := 5 - p
  let d := a[182]!
  let l := a[r]!
  let h := a[r + 1]!
  let cap := gridLimit p
  if l ≤ d ∨ h > d + q * a[cap]! ∨ 20*q*l > 2350*(l-d) then 0 else
  let lo := lowerBound cap fun i => decide (l - d < a[i+1]! * q)
  let last := lowerBound cap fun i => decide (h - d ≤ a[i+1]! * q)
  let shifts := List.range 26
  let off := lowerBound 183 fun k => shifts.all fun j =>
    let s := j+182
    decide (b[s-k]! * l ≤ b[s]! * (l-d))
  let width := lowerBound (off+1) fun k => shifts.all fun j =>
    let s := j+183
    decide (b[s]! * (h-d) ≤ b[s-off+k]! * h)
  lo ||| ((last-lo) <<< 9) ||| (off <<< 18) ||| (width <<< 27)

/-- One 36-bit entry per candidate cell, starting at index 182. A zero
entry disables the move. Other entries pack lo, length, offset and width
as four 9-bit fields. Length and width count steps between endpoints. -/
def arcTable (p : Nat) : Nat :=
  let a := endpoints p
  let b := endpoints (5-p)
  pack 36 (gridTop p - 182) fun i => arcEntry p a b (i+182)


/- Modulo 16 the units are ±3^j for 0 ≤ j < 4. Index the two lifts
modulo 32 eight places apart. Modulo 81 the powers of 2 cycle through
all 54 units, with the three lifts of each unit modulo 27 spaced by 18. -/
def uv (i : Nat) : Nat :=
  if i < 16 then
    let x := 3 ^ (i % 4)
    ((if i % 8 < 4 then x else 32 - x) + 16 * (i / 8)) % 32
  else 0

def vv (i : Nat) : Nat := if i < 54 then 2 ^ i % 81 else 0

private def units32 := (List.range 16).map uv
private def units81 := (List.range 54).map vv

/-- The list length is the sentinel for a nonunit. -/
def code (p x : Nat) : Nat :=
  if p = 3 then units32.idxOf (x % 32) else units81.idxOf (x % 81)

/-- Combine masks for equal displacements in the pullback. -/
private def addShift (mask right left : Nat) :
    List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => [(mask, right, left)]
  | (m, r, l) :: ds =>
    if r == right && l == left then (m ||| mask, r, l) :: ds
    else (m, r, l) :: addShift mask right left ds

/-- For each output residue, find the first matching input. In the split case
the other lifts are handled by intersecting the input with shifted copies
before pulling back. The orthogonal coordinate stays fixed. -/
private def shifts (units : List Nat) (stride stripe : Nat)
    (matchesInput : Nat → Nat → Bool) : List (Nat × Nat × Nat) :=
  units.zipIdx.foldl (fun ds (x, i) =>
    match units.findIdx? (matchesInput x) with
    | none => ds
    | some j => addShift (stripe <<< (stride * i)) (stride * (j-i)) (stride * (i-j)) ds) []

-- Bits have index 54*u + v. A row is 54 adjacent bits, a column
-- is the geometric sum of the 16 powers of 2^54.
private def rowBits : Nat := 2^54 - 1
private def columnBits : Nat := (2^(16*54) - 1) / rowBits

def up := shifts units32 54 rowBits fun x y => y == 3*x % 32
def vp := shifts units81 1 columnBits fun x y => y == 2*x % 81
def uc := shifts units32 54 rowBits fun x y => x == (2*y+1) % 32
def vc := shifts units81 1 columnBits fun x y => x == (3*y+1) % 81

end Stair.Construction
