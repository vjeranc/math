import Math.Shared.Graded
import Math.Decimal.Separation

set_option autoImplicit false

/-! ## The real grammar and the uniform obstruction -/

namespace ThreeFours.Decimal
open ThreeFours.Graded

inductive Unary : ℝ → ℝ → Prop where
  | neg {x} : Unary x (-x)
  | sqrt {x} : 0 ≤ x → Unary x (Real.sqrt x)
  | fact {n : ℕ} : Unary n n.factorial
  | der {n : ℕ} : Unary n (numDerangements n)

inductive Binary : ℝ → ℝ → ℝ → Prop where
  | add {x y} : Binary x y (x+y)
  | sub {x y} : Binary x y (x-y)
  | mul {x y} : Binary x y (x*y)
  | div {x y} : y ≠ 0 → Binary x y (x/y)
  | pow {x y} : PowOK x y → Binary x y (|x|^y)

/-- The union of the ten single-digit conventions. For longer literals
we deliberately allow every real in the corresponding magnitude range. -/
def Allowed (i : ℕ) (x : ℝ) : Prop :=
  (i=1 ∧ ∃ d : ℕ, d ≤ 9 ∧ (x=d ∨ x=d/10 ∨ x=d/9)) ∨
  (2 ≤ i ∧ |x| < (10:ℝ)^i)

abbrev Expr := Build Allowed Unary Binary
def Hit (x : ℝ) : Prop := ∃ n : ℕ, Goal n ∧ |x| = (n:ℝ)

variable {i n : ℕ} {x y z : ℝ}

/-- The original puzzle embeds without changing any operation or cost. -/
theorem of_four (w : ThreeFours.Writes i x) : Expr i x := by
  induction w with
  | lit h =>
    apply Build.lit
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · left; refine ⟨rfl,4,by decide,?_⟩
      rcases h with rfl|rfl|rfl <;> norm_num
    · right; rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num [abs_of_nonneg]
    right; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [abs_of_nonneg]
  | neg _ a => exact a.unary .neg
  | sqrt _ h a => exact a.unary (.sqrt h)
  | fact _ a => exact a.unary .fact
  | der _ a => exact a.unary .der
  | add _ _ a b => exact a.binary b .add
  | sub _ _ a b => exact a.binary b .sub
  | mul _ _ a b => exact a.binary b .mul
  | div _ _ h a b => exact a.binary b (.div h)
  | pow _ _ h a b => exact a.binary b (.pow h)

private theorem small (h : |x| < 100) : ¬Hit x := by
  rintro ⟨m,t,e⟩
  rw [e] at h
  have g : m < 100 := by exact_mod_cast h
  have := t.large
  omega

theorem Allowed.bound (h : Allowed i x) :
    0 < i ∧ (i = 1 → Atom x) ∧ (i ≤ 2 → ¬Hit x) := by
  rcases h with ⟨rfl,d,l,h⟩|⟨hi,h⟩
  · have u : (d:ℝ) ≤ 9 := by exact_mod_cast l
    have v : (0:ℝ) ≤ d := by positivity
    refine ⟨by decide,fun _ => Base.atom ?_,fun _ => small ?_⟩
    · rcases h with rfl|rfl|rfl <;> rw [abs_of_nonneg (by positivity)]
      · exact .inl ⟨d,.digit l,rfl⟩
      · exact .inr ⟨10,d,by decide,by omega,by push_cast; ring⟩
      exact .inr ⟨9,d,by decide,l,by push_cast; ring⟩
    rcases h with rfl|rfl|rfl <;> rw [abs_of_nonneg (by positivity)] <;> linarith
  refine ⟨by omega,by intro; omega,fun e => small ?_⟩
  rw [show i = 2 by omega] at h
  norm_num at h
  exact h

theorem Unary.preserves (u : Unary x y) (a : Atom x) : Atom y := by
  cases u with
  | neg => exact a.neg
  | sqrt h => exact a.sqrt h
  | fact => apply Base.atom; rw [Nat.abs_cast]; exact .inl ⟨_,a.natural.fact,rfl⟩
  | der => apply Base.atom; rw [Nat.abs_cast]; exact .inl ⟨_,a.natural.der,rfl⟩

/-- Entire integer semantics of one freely chosen digit, with no
transcendence input. Square roots add no integer seeds. -/
theorem one_iff (n : ℕ) : Expr 1 (n:ℝ) ↔ Seed n := by
  constructor
  · intro w
    let P (i : ℕ) (x : ℝ) := 0 < i ∧ (i = 1 → Atom x)
    suffices h : P 1 n from (h.2 rfl).natural
    apply w.bound P
    · exact fun h => ⟨h.bound.1,h.bound.2.1⟩
    · exact fun h u => ⟨h.1,fun e => u.preserves (h.2 e)⟩
    intro i j _ _ _ a b _
    have := a.1
    have := b.1
    exact ⟨by omega,by intro; omega⟩
  intro w
  induction w with
  | digit h => exact .lit (.inl ⟨rfl,_,h,.inl rfl⟩)
  | fact _ ih => exact ih.unary .fact
  | der _ ih => exact ih.unary .der

theorem first_gap : IsLeast {n : ℕ | ¬Expr 1 (n:ℝ)} 10 := by
  refine ⟨fun h => ?_,?_⟩
  · have := ((one_iff 10).mp h).size
    omega
  intro n h
  by_contra! l
  exact h ((one_iff n).mpr (.digit (by omega)))

theorem Unary.backward (u : Unary x y) (h : Hit y) : Hit x := by
  obtain ⟨m,t,e⟩ := h
  cases u with
  | neg => exact ⟨m,t,by simpa using e⟩
  | sqrt p =>
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at e
    exact ⟨m^2,t.square,by rw [abs_of_nonneg p,Nat.cast_pow,← e,Real.sq_sqrt p]⟩
  | fact => rw [Nat.abs_cast] at e; exact (t.no_fact _ (Nat.cast_injective e)).elim
  | der => rw [Nat.abs_cast] at e; exact (t.props.2.2 _ (Nat.cast_injective e)).elim

theorem Binary.separate (sc : Schanuel) (h : Binary x y z) (a : Atom x) (b : Atom y) :
    ¬ Hit z := by
  rintro ⟨m,t,e⟩
  cases h with
  | add => exact t.sum a b e
  | sub => exact t.sum a b.neg (by rwa [←sub_eq_add_neg])
  | mul => rw [abs_mul] at e; exact t.factors a.abs b.abs (.inl e.symm)
  | div => rw [abs_div] at e; exact t.factors a.abs b.abs (.inr (.inl e.symm))
  | pow =>
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at e
    exact t.power sc a b e

theorem avoids (sc : Schanuel) (w : Expr i x) (hi : i ≤ 2) : ¬ Hit x :=
  w.avoid_two hi Atom Hit Allowed.bound Unary.preserves Unary.backward (Binary.separate sc)

end ThreeFours.Decimal
