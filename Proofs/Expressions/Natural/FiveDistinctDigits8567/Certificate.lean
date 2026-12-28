import Math.Shared.NaturalExpressions.Increasing
/-! Proof certificate for an omitted class of digits. A positive list covers
    levels 1 and 2. Negative lists exclude values at levels 3, 4 and 5. -/
namespace ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false
set_option maxHeartbeats 2400000
abbrev T : ℕ := 8567

def key (x : ℕ) := if x ≤ 3 ∨ x=6 then 3 else if x=9 then 4 else x
def minusClass (m x k : ℕ) := x ≤ 9 ∧ k=1 ∧ key x ≠ m
structure Cert where
  a : List ℕ
  b : List ℕ
  c : List ℕ
  d : List ℕ

def mask : List ℕ → ℕ
  | [] => 0
  | x :: r => 2^x ||| mask r

theorem member (s : List ℕ) (x : ℕ) : (mask s).testBit x = true ↔ x ∈ s := by
  induction s with
  | nil => simp [mask]
  | cons a r ih => simp [mask,Nat.testBit_or,Nat.testBit_two_pow,ih]; tauto

def layer (c : Cert) (i : ℕ) :=
  match i with
  | 1 => c.a
  | 2 => c.b
  | 3 => c.c
  | 4 => c.d
  | _ => [T]

def ok (c : Cert) (i x : ℕ) : Bool :=
  if x > T then true else
  if i ≤ 2 then (mask (layer c i)).testBit x else !(mask (layer c i)).testBit x

def seeds (c : Cert) (m : ℕ) : Bool :=
  (List.range 10).all fun x => key x == m || ok c 1 x

def unary (c : Cert) (i : ℕ) : Bool :=
  (List.range 8).all fun x =>
    !ok c i x || (ok c i x.factorial && ok c i (numDerangements x))

def binary (c : Cert) (i j : ℕ) : Bool :=
  (layer c i).all fun x =>
    if i+j ≤ 3 then
      (layer c j).all fun y => ok c (i+j) (x+y) && ok c (i+j) (x*y)
    else
      (layer c (i+j)).all fun z =>
        (decide (z ≤ x) || !ok c j (z-x)) &&
        (decide (x < 2) || decide (z%x ≠ 0) || decide (z/x < 2) || !ok c j (z/x))

def powers (c : Cert) (i j : ℕ) : Bool :=
  (List.range 93).all fun x =>
    if x < 2 then true else
    (List.range 14).all fun y =>
      if y < 2 ∨ x^y > T then true else
      !ok c i x || !ok c j y || ok c (i+j) (x^y)

def check (c : Cert) (m : ℕ) : Bool :=
  seeds c m && (List.range 5).all fun u =>
    let i := u+1
    unary c i && !ok c i T &&
    (List.range (5-i)).all fun v =>
      let j := v+1
      (if i ≤ j then binary c i j else true) && powers c i j
end ThreeFours.Quotient.Letters.Variety
