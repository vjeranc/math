import Math.Decimal.Grammar

/-!
# An exact two-digit description for arbitrary decimal inventories

After separating the integer steps, each point is a signed iterated
square root of a literal, a sum, a product or quotient with a rational
coordinate, or a power with a rational base. The only recurrence in the
description is on natural numbers.
-/
set_option autoImplicit false

namespace ThreeFours.Decimal.Shape
open ThreeFours.Graded

variable {s i j : Stock} {S : ℝ → Prop} {x y z a : ℝ} {m n : ℕ}

/-- A signed iterated square root, including depth zero. -/
def Root (a x : ℝ) := ∃ k : ℕ, |x|^(2^k:ℕ) = |a|

def Output (m : ℕ) (a : ℝ) := a = m.factorial ∨ a = numDerangements m

/-- A graph on ℕ. From m go to any integral iterated root of m! or D_m. -/
inductive Gate (S : ℝ → Prop) : ℕ → Prop where
  | start {n : ℕ} {a : ℝ} : S a → Root a n → Gate S n
  | step {m n : ℕ} {a : ℝ} : Gate S m → Output m a → Root a n → Gate S n

def Source (S : ℝ → Prop) (a : ℝ) := S a ∨ ∃ m, Gate S m ∧ Output m a
def Close (S : ℝ → Prop) (x : ℝ) := ∃ a, Source S a ∧ Root a x

theorem include_point (h : S x) : Close S x := ⟨x,.inl h,0,by simp⟩

theorem Close.neg (h : Close S x) : Close S (-x) := by
  simpa only [Close,Root,abs_neg] using h

theorem Close.root (h : Close S (x^2)) : Close S x := by
  obtain ⟨a,u,k,e⟩ := h
  exact ⟨a,u,k+1,by rwa [pow_succ',pow_mul,← abs_pow]⟩

theorem Close.gate (h : Close S n) : Gate S n := by
  obtain ⟨a,u|⟨m,v,w⟩,r⟩ := h
  · exact .start u r
  exact .step v w r

theorem Close.unary (h : Close S x) (t : Unary x y) : Close S y := by
  cases t with
  | neg => exact h.neg
  | sqrt p => exact Close.root (by rwa [Real.sq_sqrt p])
  | fact => exact ⟨_,.inr ⟨_,h.gate,.inl rfl⟩,0,by simp⟩
  | der => exact ⟨_,.inr ⟨_,h.gate,.inr rfl⟩,0,by simp⟩

theorem Root.uses (h : Root a x) (w : Uses s a) : Uses s x := by
  obtain ⟨k,e⟩ := h
  have t : Uses s |a| := by
    rcases abs_choice a with r|r
    · rwa [r]
    rw [r]; exact w.unary .neg
  rw [← e] at t
  clear e
  have signed {z : ℝ} (u : Uses s |z|) : Uses s z := by
    rcases abs_choice z with r|r
    · rwa [← r]
    rw [r] at u; simpa using u.unary .neg
  induction k generalizing x with
  | zero => exact signed (by simpa using t)
  | succ k ih =>
    rw [pow_succ',pow_mul,← abs_pow] at t
    have u := (ih t).unary (.sqrt (sq_nonneg x))
    rw [Real.sqrt_sq_eq_abs] at u
    exact signed u

theorem Output.uses (h : Output m a) (w : Uses s m) : Uses s a := by
  rcases h with rfl|rfl
  · exact w.unary .fact
  exact w.unary .der

theorem Gate.uses (h : Gate S n) (p : ∀ {a}, S a → Uses s a) : Uses s n := by
  induction h with
  | start h r => exact r.uses (p h)
  | step _ u r ih => exact r.uses (u.uses ih)

theorem Close.uses (h : Close S x) (p : ∀ {a}, S a → Uses s a) : Uses s x := by
  obtain ⟨a,u|⟨m,v,w⟩,r⟩ := h
  · exact r.uses (p u)
  exact r.uses (w.uses (v.uses p))

def Ratio (x y z : ℝ) := z = x*y ∨ (y ≠ 0 ∧ z = x/y)

/-- Products and quotients have a rational coordinate. Powers have rational base. -/
def Line (x y z : ℝ) := z = x+y ∨
  ((¬Irrational x ∨ ¬Irrational y) ∧ Ratio x y z) ∨
  (¬Irrational x ∧ PowOK x y ∧ z = |x|^y)

def One (s : Stock) (x : ℝ) := s.card = 1 ∧ Close (Ink s) x

def Face (s : Stock) (z : ℝ) := Ink s z ∨
  ∃ i j x y, i+j=s ∧ One i x ∧ One j y ∧ Line x y z

def A₂ (s : Stock) := Close (Face s)

theorem One.uses (h : One s x) : Uses s x := h.2.uses (fun l => .lit l)

theorem Line.binary (h : Line x y z) : Binary x y z := by
  rcases h with rfl|⟨_,rfl|⟨p,rfl⟩⟩|⟨_,p,rfl⟩
  · exact .add
  · exact .mul
  · exact .div p
  exact .pow p

theorem A₂.uses (h : A₂ s x) : Uses s x := by
  apply Close.uses h
  rintro a (l|⟨i,j,x,y,rfl,u,v,g⟩)
  · exact .lit l
  exact u.uses.binary v.uses g.binary

/-- The remaining number of squarings on a single digit. -/
def Depth (s : Stock) (x : ℝ) (k : ℕ) :=
  s.card = 1 ∧ ∃ a, Source (Ink s) a ∧ |x|^(2^k:ℕ) = |a|

variable {k l : ℕ}

theorem One.at_depth (h : One s x) : ∃ k, Depth s x k := by
  obtain ⟨len,a,u,k,e⟩ := h
  exact ⟨k,len,a,u,e⟩

theorem Depth.one (h : Depth s x k) : One s x := by
  obtain ⟨len,a,u,e⟩ := h
  exact ⟨len,a,u,k,e⟩

theorem Depth.square (h : Depth s x (k+1)) : Depth s (x^2) k := by
  obtain ⟨len,a,u,e⟩ := h
  exact ⟨len,a,u,by rwa [pow_succ',pow_mul,← abs_pow] at e⟩

theorem Depth.rat (h : Depth s x 0) : ¬ Irrational x := by
  obtain ⟨len,a,u,e⟩ := h
  simp only [pow_zero,pow_one] at e
  intro ix
  have r : Irrational |a| := by
    rw [← e]
    rcases abs_choice x with t|t <;> rw [t]
    · exact ix
    exact ix.neg
  rcases u with h|⟨m,_,rfl|rfl⟩
  · cases h with
    | one d e =>
      rcases e with rfl|rfl|rfl
      · exact r ⟨|d.val|,by simp⟩
      · exact r ⟨|(d.val:ℚ)/10|,by simp⟩
      exact r ⟨|(d.val:ℚ)/9|,by simp⟩
    | two => simp at len
  · exact r ⟨m.factorial,by simp⟩
  exact r ⟨numDerangements m,by simp⟩

theorem on_line (u : One i x) (v : One j y) (l : Line x y z) : A₂ (i+j) z :=
  include_point (.inr ⟨_,_,_,_,rfl,u,v,l⟩)

theorem product (u : Depth i x k) (v : Depth j y l) (f : Ratio x y z) : A₂ (i+j) z := by
  induction k generalizing l x y z with
  | zero => exact on_line u.one v.one (.inr (.inl ⟨.inl u.rat,f⟩))
  | succ k ih =>
    cases l with
    | zero => exact on_line u.one v.one (.inr (.inl ⟨.inr v.rat,f⟩))
    | succ l =>
      apply Close.root
      apply ih u.square v.square
      rcases f with rfl|⟨n,rfl⟩
      · exact .inl (mul_pow _ _ _)
      exact .inr ⟨pow_ne_zero _ n,div_pow _ _ _⟩

theorem power (u : Depth i x k) (v : One j y) (p : PowOK x y) : A₂ (i+j) (|x|^y) := by
  induction k generalizing x with
  | zero => exact on_line u.one v (.inr (.inr ⟨u.rat,p,rfl⟩))
  | succ k ih =>
    have ok : PowOK (x^2) y := by
      rcases p with h|⟨h,t⟩|⟨h,_⟩
      · exact .inl (sq_pos_of_ne_zero h.ne')
      · exact .inr (.inl ⟨by simp [h],t⟩)
      exact .inl (sq_pos_of_ne_zero h.ne)
    apply Close.root
    rw [← Real.rpow_mul_natCast (abs_nonneg x),mul_comm,Real.rpow_natCast_mul (abs_nonneg x),
      ← abs_pow]
    exact ih u.square ok

theorem combine (u : One i x) (v : One j y) (b : Binary x y z) : A₂ (i+j) z := by
  obtain ⟨k,h⟩ := u.at_depth
  obtain ⟨l,g⟩ := v.at_depth
  cases b with
  | add => exact on_line u v (.inl rfl)
  | sub =>
    rw [sub_eq_add_neg]
    exact on_line u (y:= -y) ⟨v.1,v.2.neg⟩ (.inl rfl)
  | mul => exact product h g (.inl rfl)
  | div n => exact product h g (.inr ⟨n,rfl⟩)
  | pow p => exact power h v p

theorem cover (w : Uses s x) :
    0 < s.card ∧ (s.card = 1 → One s x) ∧ (s.card = 2 → A₂ s x) := by
  induction w with
  | lit h =>
    exact ⟨by cases h <;> simp,fun e => ⟨e,include_point h⟩,fun _ => include_point (.inl h)⟩
  | unary _ u ih =>
    exact ⟨ih.1,fun e => ⟨e,(ih.2.1 e).2.unary u⟩,fun e => Close.unary (ih.2.2 e) u⟩
  | binary _ _ b h g =>
    have := h.1
    have := g.1
    rw [Multiset.card_add]
    exact ⟨by omega,by intro; omega,fun e => combine (h.2.1 (by omega)) (g.2.1 (by omega)) b⟩

theorem one_iff (hs : s.card = 1) : Uses s x ↔ One s x :=
  ⟨fun w => (cover w).2.1 hs,One.uses⟩

/-- Exact, for each inventory separately. The right side has no
reference to expressions or to the reachability relation Uses. -/
theorem two_iff (hs : s.card = 2) : Uses s x ↔ A₂ s x :=
  ⟨fun w => (cover w).2.2 hs,A₂.uses⟩

/-! Connect the exact inventory to the original grammar at two 4s. -/
private theorem repeated {k : ℕ} (h : Writes k x) (le : k ≤ 2) :
    Uses (Multiset.replicate k 4) x := by
  induction h with
  | lit h =>
    rcases h with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,_⟩
    · apply Build.lit; apply Ink.one 4
      rcases e with rfl|rfl|rfl <;> norm_num
    · apply Build.lit; apply Ink.two 4 4
      rcases e with rfl|rfl|rfl|rfl|rfl <;> norm_num
    omega
  | neg _ ih => exact (ih le).unary .neg
  | sqrt _ p ih => exact (ih le).unary (.sqrt p)
  | fact _ ih => exact (ih le).unary .fact
  | der _ ih => exact (ih le).unary .der
  | add _ _ u v | sub _ _ u v | mul _ _ u v | div _ _ _ u v | pow _ _ _ u v =>
    rw [Multiset.replicate_add]
    apply (u (by omega)).binary (v (by omega))
    first | exact .add | exact .sub | exact .mul | exact .div (by assumption) | exact .pow (by assumption)

private theorem pure_four (h : Uses s x) (p : ∀ d ∈ s, d = (4:Fin 10)) : Writes s.card x := by
  induction h with
  | lit h =>
    apply Writes.lit
    cases h with
    | one d e =>
      obtain rfl : d = 4 := p _ (by simp)
      left; refine ⟨rfl,?_⟩
      rcases e with rfl|rfl|rfl <;> norm_num
    | two d f e =>
      obtain rfl : d = 4 := p _ (by simp)
      obtain rfl : f = 4 := p _ (by simp)
      right; left; refine ⟨rfl,?_⟩
      rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  | unary _ u ih =>
    cases u with
    | neg => exact (ih p).neg
    | sqrt q => exact (ih p).sqrt q
    | fact => exact (ih p).fact
    | der => exact (ih p).der
  | binary _ _ b u v =>
    have a := u (fun d hd => p _ (Multiset.mem_add.mpr (.inl hd)))
    have c := v (fun d hd => p _ (Multiset.mem_add.mpr (.inr hd)))
    rw [Multiset.card_add]
    cases b with
    | add => exact a.add c
    | sub => exact a.sub c
    | mul => exact a.mul c
    | div q => exact a.div c q
    | pow q => exact a.pow c q

theorem two_fours : Writes 2 x ↔ A₂ {4,4} x := by
  rw [← two_iff (by rfl)]
  exact ⟨fun h => repeated h le_rfl,fun h => pure_four h (by simp)⟩

end ThreeFours.Decimal.Shape

#print axioms ThreeFours.Decimal.Shape.one_iff
#print axioms ThreeFours.Decimal.Shape.two_iff
#print axioms ThreeFours.Decimal.Shape.two_fours
