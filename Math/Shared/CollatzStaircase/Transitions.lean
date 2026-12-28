-- Adapted from @vjeranc, lefttosolve2/open-math-agents PR 368327, Apache 2.0.
import Math.Shared.CollatzStaircase.Geometry

/-! The transition rule on 864-bit masks and the exact search at small offsets.
Both the table generator and the kernel checks use these functions. -/
namespace Stair

def allN (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allN f n

lemma allN_spec {f : Nat → Bool} {n : Nat} (h : allN f n = true) {i : Nat}
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allN, Bool.and_eq_true] at h
    obtain rfl | hl := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)
    · exact h.1
    exact ih h.2 hl

-- Evaluate the small lookup tables once. The proofs check their entries
-- with turn, splitOK, goodArc and code_ok.
def uv (i : Nat) := ((eval% Construction.pack 5 16 Construction.uv) >>> (5*i)) % 32
def vv (i : Nat) := ((eval% Construction.pack 7 54 Construction.vv) >>> (7*i)) % 128
def up : List (Nat × Nat × Nat) := eval% Construction.up
def vp : List (Nat × Nat × Nat) := eval% Construction.vp
def uc : List (Nat × Nat × Nat) := eval% Construction.uc
def vc : List (Nat × Nat × Nat) := eval% Construction.vc

def grid (p r : Nat) : Nat :=
  let seed : Nat := if p = 3 then (eval% Construction.gridSeed 3) else (eval% Construction.gridSeed 2)
  ((seed >>> (36 * (r % 26))) % 2^36) * p ^ (r / 26)

def arc3 (r : Nat) := ((eval% Construction.arcTable 3) >>> (36 * (r - 182))) % 2^36
def arc2 (r : Nat) := ((eval% Construction.arcTable 2) >>> (36 * (r - 182))) % 2^36

def pull : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | d :: ds, x => (d.1 &&& ((x >>> d.2.1) <<< d.2.2)) ||| pull ds x

def cut (p x : Nat) :=
  if p = 3 then pull uc (x &&& (x >>> 432))
  else pull vc (x &&& (x >>> 18) &&& (x >>> 36))

def rot (p x : Nat) := pull (if p = 3 then up else vp) x

def swap (p : Nat) (f : Nat → Nat → Nat) (r s : Nat) := if p = 3 then f r s else f s r

def meet (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => f (n+1) &&& meet f n

def arc (p r : Nat) := if p = 3 then arc3 r else arc2 r
def lo (c : Nat) := c % 512
def len (c : Nat) := c / 512 % 512
def off (c : Nat) := c / 262144 % 512
def wid (c : Nat) := c / 134217728 % 512
def full : Nat := 2^864 - 1

def extend (p : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, r => f r
  | n+1, r => if r < 182 then rot p (extend p f n (r+26)) else f r

/-- Below the bottom of either axis, normalize by one power at a time. -/
def normalizeCell (table : Nat → Nat → Nat) (r s : Nat) :=
  extend 3 (fun i => extend 2 (table i) 7 s) 7 r

/-- All successor cells and all possible lifts must be retained. -/
def actUsing (raw : Nat → Nat → Nat) (p r s : Nat) :=
  let c := arc p r
  if c = 0 then 0 else
    cut p (meet (fun a => meet (fun b => swap p raw (lo c + a) (s - off c + b)) (wid c)) (len c))

/-- Take the union over the allowed numbers of preparatory shifts. -/
def playUsing (raw : Nat → Nat → Nat) (p s : Nat) : Nat → Nat → Nat
  | 0, r => actUsing raw p r s
  | n+1, r => actUsing raw p r s ||| rot p (playUsing raw p s n (r+26))

def supported (raw : Nat → Nat → Nat) (r s : Nat) :=
  playUsing raw 3 s 3 r ||| playUsing raw 2 r 5 s

def den (p : Nat) := grid p 182

/- Finite starting range. Check membership using the column recurrence. -/
def search (i j z : Nat) : Nat → Bool
  | 0 => z == 0
  | n+1 => z == 0 || (i != 0 && j != 0 &&
    ((decide (3^i ≤ z+1) && (z+1-3^i) % 2 == 0 &&
      search i (j-1) ((z+1-3^i)/2) n) || search (i-1) j z n))

def seek (p a x : Nat) : Nat → Nat → Nat
  | 0, l => l
  | n+1, l =>
    let k := l + 2^n
    seek p a x n (if grid p k * a ≤ den p * x then k else l)

def code (p x : Nat) :=
  if p = 3 then ((eval% Construction.pack 5 32 (Construction.code 3)) >>> (5*(x%32))) % 32
  else ((eval% Construction.pack 6 81 (Construction.code 2)) >>> (6*(x%81))) % 64

def low (i j : Nat) := max 20 (max (3^i) (2^(j+1)))
def high (i j : Nat) := min 2351 (min (9*3^i) (16*2^(j+1)))

end Stair
