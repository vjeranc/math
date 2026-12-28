import Math.Shared.Derangements

/-! A leaf relation specifies the available literals and their charges.
Unary operations keep the charge. Binary operations add both charges.
The map passed to `run` is applied after every operation, including at a leaf. -/
namespace ThreeFours.Quotient
set_option autoImplicit false
variable {L : ℕ → ℕ → Prop}

inductive Tree (L : ℕ → ℕ → Prop) : ℕ → Type where
  | atom (x k : ℕ) (h : L x k) : Tree L k
  | fact {i} (a : Tree L i) : Tree L i
  | der {i} (a : Tree L i) : Tree L i
  | add {i j} (a : Tree L i) (b : Tree L j) : Tree L (i+j)
  | mul {i j} (a : Tree L i) (b : Tree L j) : Tree L (i+j)
  | pow {i j} (a : Tree L i) (b : Tree L j) : Tree L (i+j)

def run (f : ℕ → ℕ) : {k : ℕ} → Tree L k → ℕ
  | _,.atom x _ _ => f x
  | _,.fact a => f (run f a).factorial
  | _,.der a => f (numDerangements (run f a))
  | _,.add a b => f (run f a + run f b)
  | _,.mul a b => f (run f a * run f b)
  | _,.pow a b => f (run f a ^ run f b)

def costs (L : ℕ → ℕ → Prop) (f : ℕ → ℕ) (n : ℕ) :=
  {k : ℕ | ∃ e : Tree L k, run f e = n}

end ThreeFours.Quotient
