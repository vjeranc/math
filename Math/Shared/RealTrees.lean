import Math.Shared.RealFours

set_option autoImplicit false

/-!
# Real expressions with a recursive digit count

The tree semantics compute literals by decimal placement and interpret
powers with negative bases by an odd-root equation. `real_iff` checks
that these trees give the same values and digit counts as `Writes`.
-/
namespace ThreeFours.TreeAudit

/-- Value of k consecutive 4s as a numeral. -/
noncomputable def copies (k : ℕ) : ℝ := 4 * (10^k - 1) / 9

/-- Place a decimal point in a block of one to three fours.
With a repeating suffix, every digit after the decimal point is 4. -/
def byDigitPlacement (n : ℕ) (x : ℝ) : Prop :=
  (1 ≤ n ∧ n ≤ 3) ∧
    ((∃ i : Fin (n+1), x = copies n / 10^i.val) ∨
     (∃ i : Fin n, x = copies i.val + 4/9))

/-- The literal table is exactly the set of permitted digit placements. -/
theorem literal_iff {n : ℕ} {x : ℝ} : Literal n x ↔ byDigitPlacement n x := by
  by_cases h : 1 ≤ n ∧ n ≤ 3
  · obtain ⟨lo,hi⟩ := h
    interval_cases n <;> norm_num [byDigitPlacement, Literal, copies, Fin.exists_fin_succ] <;>
      try tauto
  · simp [byDigitPlacement, h, Literal, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega]

inductive Expr where
  | digit (count : ℕ) (value : ℝ)
  | neg (a : Expr)
  | sqrt (a : Expr)
  | fact (a : Expr)
  | der (a : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)
  | pow (a b : Expr)

def digits : Expr → ℕ
  | .digit n _ => n
  | .neg a | .sqrt a | .fact a | .der a => digits a
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b => digits a + digits b

def SignedPower (x y z : ℝ) : Prop :=
  (0 < x ∧ z = x^y) ∨ (x = 0 ∧ 0 ≤ y ∧ z = (0:ℝ)^y) ∨
    (x < 0 ∧ ∃ (m : ℤ) (n : ℕ), Odd n ∧ y = (m:ℝ)/n ∧ z^n = x^m)

/-- The predicate P is checked at every node, including leaves. -/
inductive Eval (P : ℝ → Prop) : Expr → ℝ → Prop where
  | lit {n x} : byDigitPlacement n x → P x → Eval P (.digit n x) x
  | neg {a x} : Eval P a x → P (-x) → Eval P (.neg a) (-x)
  | sqrt {a x} : Eval P a x → 0 ≤ x → P (Real.sqrt x) → Eval P (.sqrt a) (Real.sqrt x)
  | fact {a} {n : ℕ} : Eval P a n → P n.factorial → Eval P (.fact a) n.factorial
  | der {a} {n : ℕ} : Eval P a n → P (numDerangements n) → Eval P (.der a) (numDerangements n)
  | add {a b x y} : Eval P a x → Eval P b y → P (x+y) → Eval P (.add a b) (x+y)
  | sub {a b x y} : Eval P a x → Eval P b y → P (x-y) → Eval P (.sub a b) (x-y)
  | mul {a b x y} : Eval P a x → Eval P b y → P (x*y) → Eval P (.mul a b) (x*y)
  | div {a b x y} : Eval P a x → Eval P b y → y ≠ 0 → P (x/y) → Eval P (.div a b) (x/y)
  | pow {a b x y z} : Eval P a x → Eval P b y → SignedPower x y z → P z → Eval P (.pow a b) z

def Represents (P : ℝ → Prop) (i : ℕ) (x : ℝ) : Prop :=
  ∃ e : Expr, digits e = i ∧ Eval P e x

variable {i : ℕ} {a : Expr} {x y z : ℝ}

theorem SignedPower.magnitude (h : SignedPower x y z) : PowOK x y ∧ |z| = |x|^y := by
  rcases h with ⟨p,rfl⟩|⟨rfl,p,rfl⟩|⟨p,m,n,o,rfl,eq⟩
  · exact ⟨.inl p,by rw [abs_of_pos p,abs_of_nonneg (Real.rpow_nonneg p.le _)]⟩
  · exact ⟨.inr (.inl ⟨rfl,p⟩),by rw [abs_zero,abs_of_nonneg (Real.rpow_nonneg le_rfl _)]⟩
  have hn : n ≠ 0 := by obtain ⟨k,hk⟩ := o; omega
  refine ⟨.inr (.inr ⟨p,m,n,o,rfl⟩),?_⟩
  apply (pow_left_inj₀ (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _) hn).mp
  rw [← abs_pow,eq,abs_zpow,← Real.rpow_mul_natCast (abs_nonneg _),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn),Real.rpow_intCast]

theorem Eval.real {P : ℝ → Prop} (e : Eval P a x) : Writes (digits a) x := by
  induction e with
  | lit h _ => exact .lit (literal_iff.mpr h)
  | neg _ _ u => exact u.neg
  | sqrt _ hx _ u => exact u.sqrt hx
  | fact _ _ u => exact u.fact
  | der _ _ u => exact u.der
  | add _ _ _ u v => exact u.add v
  | sub _ _ _ u v => exact u.sub v
  | mul _ _ _ u v => exact u.mul v
  | div _ _ h _ u v => exact u.div v h
  | @pow a b x y z _ _ h _ u v =>
    have w := u.pow v h.magnitude.1
    rw [← h.magnitude.2] at w
    rcases abs_choice z with g|g
    · rwa [g] at w
    · rw [g] at w; simpa [digits] using w.neg

/-- Real expressions and derivations have the same values at every digit count. -/
theorem real_iff : Writes i x ↔ Represents (fun _ => True) i x := by
  constructor
  · intro w
    induction w with
    | lit h => exact ⟨_,rfl,.lit (literal_iff.mp h) trivial⟩
    | neg _ ih => obtain ⟨a,rfl,u⟩ := ih; exact ⟨a.neg,rfl,u.neg trivial⟩
    | sqrt _ h ih => obtain ⟨a,rfl,u⟩ := ih; exact ⟨a.sqrt,rfl,u.sqrt h trivial⟩
    | fact _ ih => obtain ⟨a,rfl,u⟩ := ih; exact ⟨a.fact,rfl,u.fact trivial⟩
    | der _ ih => obtain ⟨a,rfl,u⟩ := ih; exact ⟨a.der,rfl,u.der trivial⟩
    | add _ _ ih jh => obtain ⟨a,rfl,u⟩ := ih; obtain ⟨b,rfl,v⟩ := jh; exact ⟨_,rfl,u.add v trivial⟩
    | sub _ _ ih jh => obtain ⟨a,rfl,u⟩ := ih; obtain ⟨b,rfl,v⟩ := jh; exact ⟨_,rfl,u.sub v trivial⟩
    | mul _ _ ih jh => obtain ⟨a,rfl,u⟩ := ih; obtain ⟨b,rfl,v⟩ := jh; exact ⟨_,rfl,u.mul v trivial⟩
    | div _ _ h ih jh => obtain ⟨a,rfl,u⟩ := ih; obtain ⟨b,rfl,v⟩ := jh; exact ⟨_,rfl,u.div v h trivial⟩
    | @pow i j x y _ _ h ih jh =>
      obtain ⟨a,rfl,u⟩ := ih
      obtain ⟨b,rfl,v⟩ := jh
      rcases lt_trichotomy 0 x with p|rfl|p
      · rw [abs_of_pos p]
        exact ⟨_,rfl,u.pow v (.inl ⟨p,rfl⟩) trivial⟩
      · have hy : 0 ≤ y := by simpa [PowOK] using h
        rw [abs_zero]
        exact ⟨_,rfl,u.pow v (.inr (.inl ⟨rfl,hy,rfl⟩)) trivial⟩
      · rw [abs_of_neg p]
        exact ⟨_,rfl,(u.neg trivial).pow v (.inl ⟨neg_pos.mpr p,rfl⟩) trivial⟩
  · rintro ⟨a,rfl,e⟩; exact e.real

#print axioms literal_iff
#print axioms real_iff

end ThreeFours.TreeAudit
