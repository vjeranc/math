import Math.ThreeFours.Radicals
/-! An obstruction even for state systems on syntax, without assuming
    equal values have equal states. Only the fixed expression D(√4), addition
    and legal real square roots are used. -/
namespace ThreeFours.Contexts
set_option autoImplicit false
set_option maxHeartbeats 2600000
inductive Expr where
  | one
  | add (a b : Expr)
  | root (a : Expr)

noncomputable def val : Expr → ℝ
  | .one => 1
  | .add a b => val a + val b
  | .root a => Real.sqrt (val a)

def cost : Expr → ℕ
  | .one => 1
  | .add a b => cost a + cost b
  | .root a => cost a

theorem legal (e : Expr) : 0 ≤ val e ∧ Writes (cost e) (val e) := by
  induction e with
  | one => exact ⟨zero_le_one,one_digit_one⟩
  | add a b p q => exact ⟨add_nonneg p.1 q.1,p.2.add q.2⟩
  | root a p => exact ⟨Real.sqrt_nonneg _,p.2.sqrt p.1⟩

def shift (a : Expr) : ℕ → Expr
  | 0 => a
  | j+1 => .add (shift a j) .one

def roots : ℕ → Expr → Expr
  | 0,a => a
  | j+1,a => roots j (.root a)

theorem shift_val (a : Expr) (x : ℕ) : val (shift a x) = val a + x := by
  induction x with
  | zero => simp [shift]
  | succ x h => simp [shift,val,h,add_assoc]

theorem test (n j : ℕ) (a : Expr) :
    val (roots j a) = n ↔ val a = (n:ℝ)^(2^j:ℕ) := by
  induction j generalizing a with
  | zero => simp [roots]
  | succ j ih =>
    rw [roots,ih,val,pow_succ (2:ℕ),pow_mul]
    constructor
    · intro h
      rw [← h,Real.sq_sqrt (legal _).1]
    intro h
    rw [h,Real.sqrt_sq (by positivity)]

/-- The state may record any syntactic information whatsoever.
    Only extending two equal states by the same context has to preserve equality. -/
structure Reads {S : Type*} (q : Expr → S) (n : ℕ) : Prop where
  plusOne : ∀ a b, q a = q b → q (.add a .one) = q (.add b .one)
  root : ∀ a b, q a = q b → q (.root a) = q (.root b)
  accepts : ∀ a b, q a = q b → val a = n → val b = n

variable {S : Type*} {n i j : ℕ} {a b : Expr} {q : Expr → S}
theorem preserve (h : Reads q n) (eq : q a = q b) (c k : ℕ) :
    q (roots k (shift a c)) = q (roots k (shift b c)) := by
  have u : q (shift a c) = q (shift b c) := by
    induction c with
    | zero => exact eq
    | succ c ih => exact h.plusOne _ _ ih
  have v (x y : Expr) (e : q x = q y) : q (roots k x) = q (roots k y) := by
    induction k generalizing x y with
    | zero => exact e
    | succ k ih => exact ih _ _ (h.root _ _ e)
  exact v _ _ u

theorem separate (hn : 2 ≤ n) (h : Reads q n) (eq : q a = q b)
    (va : val a = i) (vb : val b = j) : i = j := by
  have le : i ≤ n^(2^i) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega : 0 < (2:ℕ))
      Nat.lt_two_pow_self.le |>.trans (Nat.pow_le_pow_left hn _))
  let c := n^(2^i)-i
  have ca : val (roots i (shift a c)) = n := by
    rw [test,shift_val,va,← Nat.cast_add]
    exact_mod_cast (Nat.add_sub_of_le le)
  have cb := h.accepts _ _ (preserve h eq c i) ca
  rw [test,shift_val,vb,← Nat.cast_add] at cb
  have u : j+c=n^(2^i) := by exact_mod_cast cb
  unfold c at u
  omega

theorem no_finite_recognizer [Finite S] (hn : 2 ≤ n) (q : Expr → S) : ¬Reads q n := by
  intro h
  obtain ⟨i,j,dif,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => q (shift .one k))
  have p (k : ℕ) : val (shift .one k) = ((1+k:ℕ):ℝ) := by simp [shift_val,val]
  exact dif (Nat.add_left_cancel (separate hn h e (p i) (p j)))

#print axioms legal
#print axioms separate
#print axioms no_finite_recognizer
end ThreeFours.Contexts
