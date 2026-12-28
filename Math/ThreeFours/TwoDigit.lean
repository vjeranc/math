import Math.ThreeFours.Radicals

/-!
# Two-digit layers and their rational projections

The parameter `P` records which rational points may start a layer. In the exact
projection, `Inner` requires witnesses for factorial and derangement inputs.
The larger set `Pair` forgets these witnesses. Every rule about outer roots,
irrational operands and products is the same for the two choices.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace ThreeFours

/-- An irrational sum of two one-digit irrational numbers. The operands
must differ by a nonzero rational factor, which need not be writable. -/
def AlignedSum (y : ℝ) : Prop :=
  Irrational y ∧ ∃ a b : ℝ, Writes 1 a ∧ Writes 1 b ∧ Irrational a ∧ Irrational b ∧
    y = a+b ∧ ∃ q : ℚ, (q:ℝ) = a/b

theorem Radical.of_rpow {x : ℝ} {q : ℚ} (hx : 0 ≤ x) (hq : q ≠ 0)
    (h : Radical (x^(q:ℝ))) : Radical x := by
  have t := h.pow q.den
  rw [clear_rpow hx q] at t
  have nz : q.num ≠ 0 := by simpa using hq
  cases hnum : q.num with
  | ofNat a =>
    rw [hnum,Int.ofNat_eq_natCast,zpow_natCast] at t
    exact Radical.of_pow (Nat.pos_of_ne_zero (show a ≠ 0 by rintro rfl; exact nz hnum)) t
  | negSucc a =>
    rw [hnum,zpow_negSucc] at t
    exact Radical.of_pow (by omega : 0 < a+1) (by simpa using t.inv)

end ThreeFours

namespace ThreeFours.QDomain

inductive Pair : ℚ → Prop where
  | lit {x : ℚ} : Literal 2 x → Pair x
  | fact (m : ℕ) : Pair m.factorial
  | der (m : ℕ) : Pair (numDerangements m)
  | sum {x y : ℚ} : Atom x → Atom y → Pair (x+y)
  | mul {x y : ℚ} : Atom x → Atom y → Pair (x*y)
  | div {x y : ℚ} : Atom x → Atom y → y ≠ 0 → Pair (x/y)
  | pow {x y z : ℚ} : Atom x → Atom y → 0 < x → 0 ≤ z →
      z^y.den = x^y.num → Pair z

def Outer (n : ℕ) (u : ℚ) : Prop :=
  ∃ k : ℕ, |u| = (n:ℚ)^(2^k : ℕ)

def Join (n : ℕ) (x y : ℚ) : Prop :=
  Outer n (x*y) ∨ Outer n (x/y) ∨ Outer n (y/x)

end ThreeFours.QDomain

namespace ThreeFours.NormalForms
open QDomain

/-- Rational values before the outer signs and square roots. -/
inductive Inner : ℚ → Prop where
  | lit {x : ℚ} : Literal 2 x → Inner x
  | fact (m : ℕ) : Writes 2 (m:ℝ) → Inner m.factorial
  | der (m : ℕ) : Writes 2 (m:ℝ) → Inner (numDerangements m)
  | sum {x y : ℚ} : Atom x → Atom y → Inner (x+y)
  | mul {x y : ℚ} : Atom x → Atom y → Inner (x*y)
  | div {x y : ℚ} : Atom x → Atom y → y ≠ 0 → Inner (x/y)
  | pow {x y z : ℚ} : Atom x → Atom y → 0 < x → 0 ≤ z →
      z^y.den = x^y.num → Inner z

variable {q : ℚ}

/-- Forget the input proof in each unary case to recover the coarser rational set. -/
theorem Inner.toPair (h : Inner q) : QDomain.Pair q := by
  cases h with
  | lit l => exact .lit l
  | fact m _ => exact .fact m
  | der m _ => exact .der m
  | sum u v => exact .sum u v
  | mul u v => exact .mul u v
  | div u v e => exact .div u v e
  | pow u v p n e => exact .pow u v p n e

end ThreeFours.NormalForms

namespace ThreeFours
open QDomain
variable {x y z : ℝ} {a b q : ℚ}

/-- An algebraic output on the exponential part forces a rational exponent. -/
theorem exponent_rat (sc : Schanuel) (u : Atom a) (p : 0 < (a:ℝ)) (n : (a:ℝ) ≠ 1)
    (v : Writes 1 y) (e : |z| = (a:ℝ)^y) (g : IsAlgebraic ℚ z) :
    ∃ r : ℚ, (r:ℝ) = y := by
  by_contra hi
  exact sc.transcendental_rpow p n u.real.one_algebraic v.one_algebraic hi (e ▸ abs_alg g)

namespace TwoDigit
open NormalForms

variable {P : ℚ → Prop}

def Projection (P : ℚ → Prop) (x : ℚ) : Prop :=
  ∃ (s : ℕ) (u : ℚ), P u ∧ |u| = |x|^(2^s : ℕ)

def Cut (P : ℚ → Prop) (n : ℕ) : Prop :=
  ∃ x y : ℚ, Atom x ∧ Projection P y ∧ (Outer n (x+y) ∨ Join n x y)

def Split (P : ℚ → Prop) (n : ℕ) : Prop :=
  Cut P n ∨ (∃ (k : ℕ) (x y : ℝ), Writes 1 x ∧ Irrational x ∧ AlignedSum y ∧
    Factor x y ((n:ℝ)^(2^k : ℕ)))

private theorem wzero : Writes 2 ((0:ℕ):ℝ) := by simpa using four.sub four
private theorem wone : Writes 2 ((1:ℕ):ℝ) := by simpa using four.div four (by norm_num)

inductive Layer (P : ℚ → Prop) : ℝ → Prop where
  | point {x : ℝ} {a : ℚ} : P a → |x| = |(a:ℝ)| → Layer P x
  | sum {x y : ℝ} : Writes 1 x → Writes 1 y → Layer P (x+y)
  | scale {x z : ℝ} {b : ℚ} : Writes 1 x → Atom b → Factor x b z → Layer P z
  | power {z y : ℝ} {a : ℚ} : Atom a → 0 < (a:ℝ) → (a:ℝ) ≠ 1 → Writes 1 y →
      |z| = (a:ℝ)^y → Layer P z

def Surface (P : ℚ → Prop) (x : ℝ) : Prop := ∃ k : ℕ, Layer P (x^(2^k:ℕ))

theorem Layer.neg (h : Layer P x) : Layer P (-x) := by
  cases h with
  | point p e => exact .point p (by rwa [abs_neg])
  | sum u v => rw [neg_add]; exact .sum u.neg v.neg
  | scale u v f => exact .scale u.neg v f.neg_left
  | power u p n v e => exact .power u p n v (by rwa [abs_neg])

theorem Layer.mem (h : Layer P x) : Surface P x := ⟨0,by simpa⟩

theorem Surface.neg (h : Surface P x) : Surface P (-x) := by
  obtain ⟨k,w⟩ := h
  cases k with
  | zero => simp only [pow_zero,pow_one] at w; exact w.neg.mem
  | succ k => exact ⟨k+1,by rwa [pow_succ',pow_mul,neg_sq,← pow_mul,← pow_succ']⟩

theorem Surface.root (h : Surface P (x^2)) : Surface P x := by
  obtain ⟨k,w⟩ := h
  exact ⟨k+1,by rwa [pow_succ',pow_mul]⟩

/-- Move through the common root depth until one coordinate is rational. -/
theorem Surface.factor (hx : Writes 1 x) (hy : Writes 1 y) (f : Factor x y z) : Surface P z := by
  obtain ⟨j,q,e⟩ := hx.one_dyadic
  induction j generalizing x y z with
  | _ =>
    by_cases ix : Irrational x
    · by_cases iy : Irrational y
      · first
        | exact (ix ⟨q,by simpa using e⟩).elim
        | rename_i ih
          rw [pow_succ',pow_mul] at e
          exact (ih (hx.one_square ix) (hy.one_square iy) f.sq e).root
      obtain ⟨b,rfl⟩ := not_not.mp iy
      exact (Layer.scale hx (b:=b) hy f).mem
    obtain ⟨a,rfl⟩ := not_not.mp ix
    exact (Layer.scale hy (b:=a) hx f.swap).mem

/-- A rational point policy must accept all values with genuine two-digit witnesses. -/
def Admits (P : ℚ → Prop) := ∀ ⦃q : ℚ⦄, Inner q → P q

theorem Surface.power (keep : Admits P) (hx : Writes 1 x) (hy : Writes 1 y) : Surface P (|x|^y) := by
  obtain ⟨j,q,e⟩ := hx.abs.one_dyadic
  induction j generalizing x with
  | _ =>
    by_cases ix : Irrational |x|
    · first
      | exact (ix ⟨q,by simpa using e⟩).elim
      | rename_i ih
        rw [pow_succ',pow_mul] at e
        apply Surface.root
        rw [← Real.rpow_mul_natCast (abs_nonneg x),mul_comm,Real.rpow_natCast_mul (abs_nonneg x)]
        simpa only [abs_of_nonneg (sq_nonneg |x|)] using
          ih (hx.abs.one_square ix) (by rwa [abs_of_nonneg (sq_nonneg _)])
    have unit : Surface P 1 := (Layer.point (keep (.fact 0 wzero)) (by norm_num : |(1:ℝ)| = |((Nat.factorial 0:ℚ):ℝ)|)).mem
    by_cases z : |x| = 0
    · rw [z]
      by_cases h : y = 0
      · rwa [h,Real.rpow_zero]
      rw [Real.zero_rpow h]
      exact (Layer.point (keep (.der 1 wone)) (by norm_num [show numDerangements 1=0 by decide])).mem
    by_cases o : |x| = 1
    · rwa [o,Real.one_rpow]
    obtain ⟨b,hb⟩ := not_not.mp ix
    have pb := (abs_nonneg x).lt_of_ne (Ne.symm z)
    exact (Layer.power (a:=b) (by rw [Atom,hb]; exact hx.abs) (by rwa [hb]) (by rwa [hb])
      hy (by rw [hb,abs_of_pos (Real.rpow_pos_of_pos pb _)])).mem

/-- The only induction over the grammar at grade two. -/
theorem surface (keep : Admits P) {i : ℕ} (w : Writes i x) : i = 2 → Surface P x := by
  induction w with
  | lit h =>
    rintro rfl
    obtain ⟨q,rfl⟩ := h.rational_small (by decide)
    exact (Layer.point (keep (.lit h)) rfl).mem
  | neg _ ih => exact fun g => (ih g).neg
  | sqrt _ hx ih => exact fun g => Surface.root (by rw [Real.sq_sqrt hx]; exact ih g)
  | @fact i n h _ => rintro rfl; exact (Layer.point (keep (.fact n h)) (by simp)).mem
  | @der i n h _ => rintro rfl; exact (Layer.point (keep (.der n h)) (by simp)).mem
  | @add i j x y hx hy _ _ | @sub i j x y hx hy _ _ | @mul i j x y hx hy _ _
  | @div i j x y hx hy _ _ _ | @pow i j x y hx hy _ _ _ =>
    intro h
    have := hx.positive
    have := hy.positive
    obtain rfl : i = 1 := by omega
    obtain rfl : j = 1 := by omega
    first
    | exact (Layer.sum hx hy).mem
    | rw [sub_eq_add_neg]; exact (Layer.sum hx hy.neg).mem
    | exact Surface.factor hx hy (.inl rfl)
    | exact Surface.factor hx hy (.inr (.inl rfl))
    | exact Surface.power keep hx hy

theorem Layer.rational (keep : Admits P) (sc : Schanuel) (h : Layer P z) (eq : (q:ℝ) = z) :
    ∃ u, P u ∧ |u| = |q| := by
  have lift {u : ℚ} (w : Inner u) (e : (u:ℝ) = (q:ℝ)) : ∃ v, P v ∧ |v| = |q| :=
    ⟨u,keep w,by rw [Rat.cast_injective (α:=ℝ) e]⟩
  by_cases nq : q = 0
  · subst q; exact ⟨_,keep (.der 1 wone),by norm_num [show numDerangements 1=0 by decide]⟩
  have nz : z ≠ 0 := by rw [← eq]; exact_mod_cast nq
  cases h with
  | point u e => exact ⟨_,u,by rw [← eq] at e; exact_mod_cast e.symm⟩
  | sum u v =>
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := u.one_radical.rational_sum v.one_radical nq eq.symm
    exact lift (.sum (x:=a) (y:=b) u v) (by rw [Rat.cast_add,eq])
  | @scale x z b u v f =>
    obtain ⟨a,rfl⟩ := (f.rat_iff nz ⟨q,eq⟩).mpr ⟨b,rfl⟩
    have na : a ≠ 0 := by exact_mod_cast (f.nz nz).1
    have nb : b ≠ 0 := by exact_mod_cast (f.nz nz).2
    have wa : Atom a := u
    rcases f with rfl|rfl|rfl
    · exact lift (.mul wa v) (by rw [Rat.cast_mul,eq])
    · exact lift (.div wa v nb) (by rw [Rat.cast_div,eq])
    exact lift (.div v wa na) (by rw [Rat.cast_div,eq])
  | @power z y a u p n v e =>
    obtain ⟨b,rfl⟩ := exponent_rat sc u p n v e (eq ▸ isAlgebraic_ratCast ℚ q)
    refine ⟨|q|,keep (.pow u (y:=b) v (by exact_mod_cast p) (abs_nonneg _) ?_),abs_abs q⟩
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_pow,Rat.cast_abs,eq,e,clear_rpow p.le,Rat.cast_zpow]

theorem Surface.shadow (keep : Admits P) (sc : Schanuel) (h : Surface P (q:ℝ)) : Projection P q := by
  obtain ⟨k,w⟩ := h
  obtain ⟨u,v,e⟩ := w.rational keep sc (Rat.cast_pow q (2^k:ℕ))
  exact ⟨k,u,v,by rwa [← abs_pow]⟩

theorem Layer.radical_or_sum (sc : Schanuel) (h : Layer P z) (g : IsAlgebraic ℚ z) :
    Radical z ∨ ∃ u v : ℝ, Writes 1 u ∧ Writes 1 v ∧ z = u+v := by
  cases h with
  | @point _ a _ e =>
    left; apply Radical.of_abs; rw [e,← Rat.cast_abs]; exact Radical.rat _
  | sum u v => exact .inr ⟨_,_,u,v,rfl⟩
  | scale u v f =>
    have i := u.one_radical
    have j := v.real.one_radical
    left
    rcases f with rfl|rfl|rfl
    · exact i.mul j
    · exact i.div j
    exact j.div i
  | power u p n v e =>
    obtain ⟨r,rfl⟩ := exponent_rat sc u p n v e g
    left; apply Radical.of_abs; rw [e]; exact u.real.one_radical.rpow p.le r

/-- Only chords and mixed products can be irrational dyadic radicals
at depth zero. A rational base with a one-digit rational exponent has odd
denominator, while a nontrivial dyadic radical has even degree. -/
theorem Layer.dyadic (sc : Schanuel) (h : Layer P z) (iz : Irrational z) (dz : DyadicRoot z) :
    (∃ u v : ℝ, Writes 1 u ∧ Writes 1 v ∧ z = u+v) ∨
    (∃ (u : ℝ) (b : ℚ), Writes 1 u ∧ Atom b ∧ Factor u b z) := by
  have irr : Irrational |z| := by rcases abs_choice z with f|f <;> rw [f]; exact iz; exact iz.neg
  cases h with
  | @point _ a _ e => exact (irr ⟨|a|,by rw [Rat.cast_abs,e]⟩).elim
  | sum u v => exact .inl ⟨_,_,u,v,rfl⟩
  | scale u v f => exact .inr ⟨_,_,u,v,f⟩
  | @power z y a u p n v e =>
    obtain ⟨b,rfl⟩ := exponent_rat sc u p n v e dz.radical.algebraic
    have d : DyadicRoot |z| := by
      obtain ⟨k,r,hr⟩ := dz
      exact ⟨k,|r|,by rw [Rat.cast_abs,hr,abs_pow]⟩
    exact (d.odd_irrational irr v.odd_den ⟨a^b.num,by rw [e,clear_rpow p.le,Rat.cast_zpow]⟩).elim

theorem Surface.abs {x : ℝ} (w : Surface P x) : Surface P |x| := by
  rcases abs_choice x with h|h
  · rwa [h]
  rw [h]; exact w.neg

end TwoDigit

abbrev QDomain.Shadow := TwoDigit.Projection Pair
abbrev QDomain.Cut := TwoDigit.Cut Pair
abbrev Face := TwoDigit.Layer Pair
abbrev A₂ := TwoDigit.Surface Pair

theorem A₂.factor (hx : Writes 1 x) (hy : Writes 1 y) (f : Factor x y z) : A₂ z :=
  TwoDigit.Surface.factor hx hy f

theorem A₂.power (hx : Writes 1 x) (hy : Writes 1 y) : A₂ (|x|^y) :=
  TwoDigit.Surface.power (fun _ w => w.toPair) hx hy

theorem Face.rational (sc : Schanuel) (h : Face z) (eq : (q:ℝ) = z) :
    ∃ u, Pair u ∧ |u| = |q| :=
  TwoDigit.Layer.rational (fun _ w => w.toPair) sc h eq

theorem Writes.surface {i : ℕ} (w : Writes i x) : i = 2 → A₂ x :=
  TwoDigit.surface (fun _ h => h.toPair) w

theorem A₂.shadow (sc : Schanuel) (h : A₂ (q:ℝ)) : Shadow q :=
  TwoDigit.Surface.shadow (fun _ w => w.toPair) sc h

namespace NormalForms

abbrev Projection := TwoDigit.Projection Inner
abbrev RationalCut := TwoDigit.Cut Inner
abbrev Split := TwoDigit.Split Inner
abbrev Layer := TwoDigit.Layer Inner
abbrev Surface := TwoDigit.Surface Inner

theorem Surface.factor (hx : Writes 1 x) (hy : Writes 1 y) (f : Factor x y z) : Surface z :=
  TwoDigit.Surface.factor hx hy f

theorem Surface.power (hx : Writes 1 x) (hy : Writes 1 y) : Surface (|x|^y) :=
  TwoDigit.Surface.power (fun _ w => w) hx hy

theorem Layer.rational (sc : Schanuel) (h : Layer z) (eq : (q:ℝ) = z) :
    ∃ u, Inner u ∧ |u| = |q| :=
  TwoDigit.Layer.rational (fun _ w => w) sc h eq

theorem surface {i : ℕ} (w : Writes i x) : i = 2 → Surface x :=
  TwoDigit.surface (fun _ h => h) w

theorem Surface.shadow (sc : Schanuel) (h : Surface (q:ℝ)) : Projection q :=
  TwoDigit.Surface.shadow (fun _ w => w) sc h

theorem Layer.toFace (h : Layer z) : Face z := by
  cases h with
  | point u e => exact .point u.toPair e
  | sum u v => exact .sum u v
  | scale u v f => exact .scale u v f
  | power u p n v e => exact .power u p n v e

end NormalForms
end ThreeFours
