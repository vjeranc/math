import Proofs.Expressions.Real.MinimumFor91.Rad

namespace ThreeFours.NinetyOne.Rad
open Nat QDomain QDomain.Checks Cancel
set_option autoImplicit false
set_option maxHeartbeats 250000000
set_option maxRecDepth 32768

abbrev Rows := List (List ℕ)
def cell (v : List ℕ) (x : ℕ) := v[x]?.getD 0
def row (v : Rows) (x : ℕ) := v[x]?.getD []
def pick (v : Rows) (x y : ℕ) := cell (row v x) y

def Seeds (p : ℕ) (r : Rows) := ∀ a : Fin p,
    (1+a.val)*(1+a.val)%p ∈ row r (a.val*a.val%p) ∧
    ∀ b ∈ row r a.val, b*b%p ∈ row r (a.val*a.val%p)
instance (p : ℕ) (r : Rows) : Decidable (Seeds p r) := by unfold Seeds; infer_instance

theorem Seeds.mem {p : ℕ} [Fact p.Prime] {r : Rows} (s : Seeds p r) (a : ZMod p) (j : ℕ) :
    ((1+a)^(2^(j+1):ℕ)).val ∈ row r (a^(2^(j+1):ℕ)).val := by
  induction j with
  | zero =>
    have e : (1+a:ZMod p).val = (1+a.val)%p := by rw [ZMod.val_add,ZMod.val_one]
    rw [pow_one,sq,sq,ZMod.val_mul,ZMod.val_mul,e,← Nat.mul_mod]
    exact (s ⟨_,a.val_lt⟩).1
  | succ j ih =>
    rw [pow_succ (2:ℕ) (j+1),pow_mul,pow_mul,sq,sq,ZMod.val_mul,ZMod.val_mul]
    exact (s ⟨_,ZMod.val_lt _⟩).2 _ ih

def Cols (p : ℕ) (c : List ℕ) := ∀ v ∈ candidates.zipIdx, (cell c (v.1%p)).testBit v.2 = true
instance (p : ℕ) (c : List ℕ) : Decidable (Cols p c) := by unfold Cols; infer_instance

def Valid (p : ℕ) (c : List ℕ) (r a : Rows) (xs : List ℕ) :=
  (∀ x ∈ mag, x%p ∈ xs) ∧ (row a 0 = c) ∧
  ∀ x ∈ xs, ∀ u : Fin p, ∀ v ∈ row r u.val,
    let source := cell c (x*v%p)
    source &&& pick a x (x*u.val%p) = source

instance (p : ℕ) (c : List ℕ) (r a : Rows) (xs : List ℕ) :
    Decidable (Valid p c r a xs) := by unfold Valid; infer_instance

def Pass (p : ℕ) (a : Rows) := ∀ {X Y q Q : ℚ} {h : ℕ}, Coordinates X Y q Q h →
    ∀ {x y : ℕ} {v : ℕ × ℕ}, x ∈ mag → Rep X (x:V) → Rep Y (y:V) →
    v ∈ candidates.zipIdx → Compatible Q v.1 → (pick a (x%p) (y%p)).testBit v.2 = true

theorem sound {p : ℕ} (hp : p ∈ primes) {c : List ℕ} {r a : Rows} {xs : List ℕ}
    (sc : Cols p c) (sr : Seeds p r) (sa : Valid p c r a xs) : Pass p a := by
  intro X Y q Q h s x y v mx hx hy mv cu
  obtain ⟨pr,d,_⟩ := prime _ hp
  let : Fact p.Prime := ⟨pr⟩
  have b := sc v mv
  rcases local_chart s (hx.project d) (hy.project d) with ⟨z,f⟩|⟨u,uy,uq⟩
  · have eq := congrArg ZMod.val (f.unique (cu _ hp))
    rw [ZMod.val_natCast,ZMod.val_natCast] at eq
    rw [pick,Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp z),sa.2.1,eq]
    exact b
  obtain ⟨j,rfl⟩ := s.dyadic
  have eq := congrArg ZMod.val ((cu _ hp).unique uq)
  have ey := congrArg ZMod.val uy
  rw [ZMod.val_natCast,ZMod.val_mul,ZMod.val_natCast] at eq ey
  rw [eq] at b
  rw [ey]
  have z := sa.2.2 _ (sa.1 _ mx) ⟨_,ZMod.val_lt _⟩ _ (sr.mem u j)
  have l := congrArg (fun w : ℕ => w.testBit v.2) z
  dsimp only at l
  simpa only [Nat.testBit_and,b,Bool.true_and] using l

-- Propose the bit masks. Only the three predicates above are trusted by the proof.
def columns (p : ℕ) : List ℕ :=
  (candidates.zipIdx.foldl (fun u v =>
    u.modify (v.1%p) (fun z => z ||| (1 <<< v.2))) (Array.replicate p 0)).toList

def roots (p : ℕ) : Rows := Id.run do
  let mut out : Array (List ℕ) := Array.replicate p []
  for a in [:p] do
    let mut x := a
    let mut y := 1+a
    for _ in [:24] do
      x := x*x%p
      y := y*y%p
      if (out[x]?.getD []).contains y then break
      out := out.modify x (y :: ·)
  return out.toList

def xs (p : ℕ) := (mag.map (· % p)).eraseDups
def make (p : ℕ) (u : List ℕ) (c : List ℕ) (r : Rows) : Rows := Id.run do
  let mut out : Array (List ℕ) := Array.replicate p []
  for x in u do
    let mut a : Array ℕ := Array.replicate p 0
    for t in [:p] do
      for b in row r t do
        a := a.modify (x*t%p) (fun v => v ||| cell c (x*b%p))
    out := out.set! x a.toList
  return (out.set! 0 c).toList

end ThreeFours.NinetyOne.Rad
