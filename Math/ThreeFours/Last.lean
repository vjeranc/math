import Math.Shared.RealFours

set_option autoImplicit false

/-!
# The last operation with three fours

Peel off signs and square roots. An expression for n leaves an expression
of magnitude n^(2^k) for some k. A unary ending retains its input witness.
A binary ending has one digit on one side and two on the other. We always
put the one-digit side first, retaining both orders of division and power.
This decomposition uses only the grammar.
-/

namespace ThreeFours

def Arithmetic (x y t : ℝ) : Prop :=
  |x+y| = t ∨ |x-y| = t ∨ |x*y| = t ∨
    (y ≠ 0 ∧ |x/y| = t) ∨ (x ≠ 0 ∧ |y/x| = t)

def Last (x y t : ℝ) : Prop :=
  Arithmetic x y t ∨ |x|^y = t ∨ |y|^x = t

theorem Last.symm {x y t : ℝ} (h : Last x y t) : Last y x t := by
  unfold Last Arithmetic at *
  rw [add_comm y x, abs_sub_comm y x, mul_comm y x]
  tauto

def AtTop (n : ℕ) : Prop :=
  ∃ (k : ℕ) (x y : ℝ), Writes 1 x ∧ Writes 2 y ∧ Last x y ((n : ℝ)^(2^k : ℕ))

/-- Order a binary split by its two positive digit counts. -/
theorem Last.atTop {i j k n : ℕ} {x y : ℝ}
    (top : Last x y ((n : ℝ)^(2^k : ℕ))) (hx : Writes i x) (hy : Writes j y)
    (h : i + j = 3) : AtTop n := by
  have := hx.positive
  have := hy.positive
  rcases show (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) by omega with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨k,x,y,hx,hy,top⟩
  · exact ⟨k,y,x,hy,hx,top.symm⟩

/-- The four ways a three-digit expression can end after removing signs and roots. -/
inductive Ending (n : ℕ) : Prop where
  | literal {k : ℕ} {x : ℝ} : Literal 3 x → |x| = (n:ℝ)^(2^k:ℕ) → Ending n
  | fact {k m : ℕ} : Writes 3 (m:ℝ) → m.factorial = n^(2^k:ℕ) → Ending n
  | der {k m : ℕ} : Writes 3 (m:ℝ) → numDerangements m = n^(2^k:ℕ) → Ending n
  | binary : AtTop n → Ending n

theorem Writes.ending {i n : ℕ} {z : ℝ} (w : Writes i z) :
    i = 3 → ∀ k : ℕ, |z| = (n:ℝ)^(2^k:ℕ) → Ending n := by
  have binary {a b k : ℕ} {x y : ℝ} (u : Writes a x) (v : Writes b y) (h : a+b=3)
      (e : Last x y ((n:ℝ)^(2^k:ℕ))) : Ending n :=
    .binary (e.atTop u v h)
  induction w with
  | lit h => rintro rfl k e; exact .literal h e
  | neg _ ih => intro he k e; exact ih he k (by simpa using e)
  | sqrt _ hx ih =>
    intro he k e
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at e
    exact ih he (k+1) (by rw [pow_succ (2:ℕ),pow_mul,← e,Real.sq_sqrt hx,abs_of_nonneg hx])
  | fact u =>
    rintro rfl k e
    rw [Nat.abs_cast] at e
    exact .fact (k:=k) u (by exact_mod_cast e)
  | der u =>
    rintro rfl k e
    rw [Nat.abs_cast] at e
    exact .der (k:=k) u (by exact_mod_cast e)
  | add u v _ _ => intro h k e; exact binary (k:=k) u v h (.inl (.inl e))
  | sub u v _ _ => intro h k e; exact binary (k:=k) u v h (.inl (.inr (.inl e)))
  | mul u v _ _ => intro h k e; exact binary (k:=k) u v h (.inl (.inr (.inr (.inl e))))
  | div u v ne _ _ => intro h k e; exact binary (k:=k) u v h (.inl (.inr (.inr (.inr (.inl ⟨ne,e⟩)))))
  | pow u v _ _ _ =>
    intro h k e
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at e
    exact binary (k:=k) u v h (.inr (.inl e))

set_option maxHeartbeats 2600000 in
/-- Among the three-digit literals, only 444 can reach an integer at least 45
by repeated square roots, and it does so at depth zero. -/
theorem Literal.eq_444_of_dyadic_power {n k : ℕ} {x : ℝ} (l : Literal 3 x)
    (h : 45 ≤ n) (t : |x| = (n:ℝ)^(2^k:ℕ)) : n = 444 := by
  have low : 45 ≤ (n:ℝ) := by exact_mod_cast h
  have upper : (n:ℝ) ≤ |x| := by
    rw [t]
    exact le_self_pow₀ (by linarith) (by positivity)
  have xeq : x = 444 := by
    simp only [Literal] at l
    rcases l with ⟨q,_⟩|⟨q,_⟩|⟨_,q⟩
    · omega
    · omega
    rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at upper ⊢ <;> linarith
  rw [xeq,abs_of_pos (by norm_num)] at t
  cases k with
  | zero => norm_num at t; exact_mod_cast t.symm
  | succ k =>
    have z := pow_le_pow_right₀ (show (1:ℝ) ≤ n by linarith)
      (show 2 ≤ (2:ℕ)^(k+1) by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ k+1 by omega))
    nlinarith

end ThreeFours
