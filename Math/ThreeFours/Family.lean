import Math.ThreeFours.Radicals

set_option autoImplicit false

/-! ## The last binary operation, up to signs and square roots -/

namespace ThreeFours

/-- Orbit of 16 under squaring modulo 22. -/
def Cycle (a : ℕ) : Prop := a = 16 ∨ a = 14 ∨ a = 20 ∨ a = 4

instance (a : ℕ) : Decidable (Cycle a) := by unfold Cycle; infer_instance

structure Target (n : ℕ) : Prop where
  separated : Separated n
  large : 444 < n
  three : ¬3 ∣ n
  cycle : Cycle (n%22)

theorem Target.sq {n : ℕ} (h : Target n) : Target (n^2) := by
  refine ⟨h.separated.pow (by decide), h.large.trans_le (Nat.le_self_pow (by decide) _),
    fun d => h.three ((show Nat.Prime 3 by decide).dvd_of_dvd_pow d), ?_⟩
  rw [Nat.pow_mod]
  rcases h.cycle with h|h|h|h <;> rw [h] <;> decide

theorem Target.pow_two {n : ℕ} (h : Target n) (k : ℕ) : Target (n^(2^k)) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ, pow_mul]; exact ih.sq

theorem Target.not_fact {n : ℕ} (h : Target n) (m : ℕ) : m.factorial ≠ n := by
  intro e
  have large := h.large
  by_cases hm : 3 ≤ m
  · exact h.three (e ▸ Nat.dvd_factorial (by decide) hm)
  · have := Nat.factorial_le (show m ≤ 2 by omega)
    rw [show Nat.factorial 2 = 2 by decide] at this
    omega

/-- No derangement number lands on the four-cycle, regardless of its input. -/
theorem Target.not_der {n : ℕ} (h : Target n) (m : ℕ) : numDerangements m ≠ n := by
  intro e
  have avoid : ∀ r : Fin 22, ¬ Cycle (derMod 22 r.val) := by decide +kernel
  have hn := h.cycle
  rw [← e, der_period 22 m (by decide) (by decide)] at hn
  exact avoid ⟨m%22, by omega⟩ hn

def Arithmetic (x y t : ℝ) : Prop :=
  |x+y| = t ∨ |x-y| = t ∨ |x*y| = t ∨
    (y ≠ 0 ∧ |x/y| = t) ∨ (x ≠ 0 ∧ |y/x| = t)

def Last (x y t : ℝ) : Prop :=
  Arithmetic x y t ∨ |x|^y = t ∨ |y|^x = t

private theorem Last.symm {x y t : ℝ} (h : Last x y t) : Last y x t := by
  unfold Last Arithmetic at *
  rw [add_comm y x, abs_sub_comm y x, mul_comm y x]
  tauto

def AtTop (n : ℕ) : Prop :=
  ∃ (k : ℕ) (x y : ℝ), Writes 1 x ∧ Writes 2 y ∧ Last x y ((n : ℝ)^(2^k : ℕ))

private theorem reorder {i j : ℕ} {x y : ℝ} {n : ℕ} (hx : Writes i x) (hy : Writes j y)
    (h : i+j=3) (top : Last x y n) : AtTop n := by
  have := hx.positive
  have := hy.positive
  unfold AtTop
  rcases show (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) by omega with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0,x,y,hx,hy,by simpa using top⟩
  · exact ⟨0,y,x,hy,hx,by simpa using top.symm⟩

theorem extract {i : ℕ} {z : ℝ} (h : Writes i z) :
    i = 3 → ∀ {n : ℕ}, Target n → |z| = n → AtTop n := by
  induction h with
  | lit h =>
    intro he n hn e
    have hl : (444:ℝ) < n := by exact_mod_cast hn.large
    rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩
    · omega
    · omega
    · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at e <;> linarith
  | neg _ ih =>
    intro he n hn e
    exact ih he hn (by simpa using e)
  | sqrt _ hx ih =>
    intro he n hn e
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at e
    obtain ⟨k,x,y,hx',hy',top⟩ := ih he hn.sq (by
      rw [abs_of_nonneg hx, Nat.cast_pow, ← e, Real.sq_sqrt hx])
    refine ⟨k+1,x,y,hx',hy',?_⟩
    rw [pow_succ', pow_mul]
    simpa only [Nat.cast_pow] using top
  | fact =>
    intro _ n hn e
    rw [Nat.abs_cast, Nat.cast_inj] at e
    exact (hn.not_fact _ e).elim
  | der =>
    intro _ n hn e
    rw [Nat.abs_cast, Nat.cast_inj] at e
    exact (hn.not_der _ e).elim
  | add hx hy _ _ =>
    intro he n _ e
    exact reorder hx hy he (.inl (.inl e))
  | sub hx hy _ _ =>
    intro he n _ e
    exact reorder hx hy he (.inl (.inr (.inl e)))
  | mul hx hy _ _ =>
    intro he n _ e
    exact reorder hx hy he (.inl (.inr (.inr (.inl e))))
  | div hx hy ne _ _ =>
    intro he n _ e
    exact reorder hx hy he (.inl (.inr (.inr (.inr (.inl ⟨ne,e⟩)))))
  | pow hx hy _ _ _ =>
    intro he n _ e
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at e
    exact reorder hx hy he (.inr (.inl e))

end ThreeFours

/-! Clearing rational powers of roots of factorials and derangements. -/
namespace ThreeFours

/-- Satisfied by the target family with coefficient 1000. Also allows a
single factor of 59, by taking the coefficient to be zero. -/
def Primitive (n : ℕ) : Prop :=
  ∃ c : ℕ, n.factorization 59 = c * n.factorization 2 + 1

theorem primitive_of_shape {n L c : ℕ} (h : n.factorization 2 = L)
    (g : n.factorization 59 = c * L + 1) : Primitive n := ⟨c, by rwa [h]⟩

private def PowerResidue (r : ℕ) := Cycle r ∨ r = 12

private instance (r : ℕ) : Decidable (PowerResidue r) := by
  unfold PowerResidue
  infer_instance

private theorem residue_pow {n : ℕ} (h : Target n) {k : ℕ} (hk : 0 < k) :
    PowerResidue (n^k % 22) := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one]; exact Or.inl h.cycle
  | succ k _ ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with (a|a|a|a)|a <;> rcases h.cycle with b|b|b|b <;> rw [a,b] <;> decide

/-- Even arbitrary positive powers of a target cannot be factorials
or derangements. Only one more residue occurs, namely 12 modulo 22. -/
theorem Target.not_power {n : ℕ} (h : Target n) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    m.factorial ≠ n^k ∧ numDerangements m ≠ n^k := by
  constructor
  · intro e
    by_cases hm : 3 ≤ m
    · have h3 : 3 ∣ n^k := e ▸ Nat.dvd_factorial (by decide) hm
      exact h.three ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h3)
    · have hf := Nat.factorial_le (show m ≤ 2 by omega)
      rw [show Nat.factorial 2 = 2 by decide] at hf
      have := h.large.trans_le (Nat.le_self_pow hk.ne' _)
      omega
  · intro e
    have avoid : ∀ r : Fin 22, ¬ PowerResidue (derMod 22 r.val) := by decide +kernel
    have hn := residue_pow h hk
    rw [← e, der_period 22 m (by decide) (by decide)] at hn
    exact avoid ⟨m%22, by omega⟩ hn

end ThreeFours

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

/-- The rational projection of the two-digit set. -/
def Shadow (x : ℚ) : Prop := ∃ (s : ℕ) (u : ℚ), Pair u ∧ |u| = |x|^(2^s : ℕ)

end ThreeFours.QDomain

/-! ## The two-digit set as an inverse image under squaring

The four types below are rational points, sums, products with a rational
coordinate (including either quotient), and powers with a rational base.
We permit arbitrary inputs of a last factorial or subfactorial. -/
namespace ThreeFours
open QDomain

inductive Face : ℝ → Prop where
  | point {x : ℝ} {a : ℚ} : Pair a → |x| = |(a:ℝ)| → Face x
  | sum {x y : ℝ} : Writes 1 x → Writes 1 y → Face (x+y)
  | scale {x z : ℝ} {b : ℚ} : Writes 1 x → Atom b → Factor x b z → Face z
  | power {z y : ℝ} {a : ℚ} : Atom a → 0 < (a:ℝ) → (a:ℝ) ≠ 1 → Writes 1 y →
      |z| = (a:ℝ)^y → Face z

def A₂ (x : ℝ) : Prop := ∃ k : ℕ, Face (x^(2^k:ℕ))

variable {x y z : ℝ} {a b : ℚ}

theorem Face.neg (h : Face x) : Face (-x) := by
  cases h with
  | point p e => exact .point p (by rwa [abs_neg])
  | sum u v => rw [neg_add]; exact .sum u.neg v.neg
  | scale u v f => exact .scale u.neg v f.neg_left
  | power u p n v e => exact .power u p n v (by rwa [abs_neg])

theorem Face.mem (h : Face x) : A₂ x := ⟨0,by simpa⟩

theorem A₂.neg (h : A₂ x) : A₂ (-x) := by
  obtain ⟨k,w⟩ := h
  cases k with
  | zero => simp only [pow_zero,pow_one] at w; exact w.neg.mem
  | succ k => exact ⟨k+1,by rwa [pow_succ',pow_mul,neg_sq,← pow_mul,← pow_succ']⟩

theorem A₂.root (h : A₂ (x^2)) : A₂ x := by
  obtain ⟨k,w⟩ := h
  exact ⟨k+1,by rwa [pow_succ',pow_mul]⟩

/-- Move through the common root depth until one coordinate is rational. -/
theorem A₂.factor (hx : Writes 1 x) (hy : Writes 1 y) (f : Factor x y z) : A₂ z := by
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
      exact (Face.scale hx (b:=b) hy f).mem
    obtain ⟨a,rfl⟩ := not_not.mp ix
    exact (Face.scale hy (b:=a) hx f.swap).mem

theorem A₂.power (hx : Writes 1 x) (hy : Writes 1 y) : A₂ (|x|^y) := by
  obtain ⟨j,q,e⟩ := hx.abs.one_dyadic
  induction j generalizing x with
  | _ =>
    by_cases ix : Irrational |x|
    · first
      | exact (ix ⟨q,by simpa using e⟩).elim
      | rename_i ih
        rw [pow_succ',pow_mul] at e
        apply A₂.root
        rw [← Real.rpow_mul_natCast (abs_nonneg x),mul_comm,Real.rpow_natCast_mul (abs_nonneg x)]
        simpa only [abs_of_nonneg (sq_nonneg |x|)] using
          ih (hx.abs.one_square ix) (by rwa [abs_of_nonneg (sq_nonneg _)])
    have unit : A₂ 1 := (Face.point (.fact 0) (by norm_num : |(1:ℝ)| = |((Nat.factorial 0:ℚ):ℝ)|)).mem
    by_cases z : |x| = 0
    · rw [z]
      by_cases h : y = 0
      · rwa [h,Real.rpow_zero]
      rw [Real.zero_rpow h]
      exact (Face.point (.der 1) (by norm_num [show numDerangements 1=0 by decide])).mem
    by_cases o : |x| = 1
    · rwa [o,Real.one_rpow]
    obtain ⟨b,hb⟩ := not_not.mp ix
    have pb := (abs_nonneg x).lt_of_ne (Ne.symm z)
    exact (Face.power (a:=b) (by rw [Atom,hb]; exact hx.abs) (by rwa [hb]) (by rwa [hb])
      hy (by rw [hb,abs_of_pos (Real.rpow_pos_of_pos pb _)])).mem

/-- The only induction over the grammar at grade two. -/
theorem Writes.surface {i : ℕ} (w : Writes i x) : i = 2 → A₂ x := by
  induction w with
  | lit h =>
    rintro rfl
    obtain ⟨q,rfl⟩ := h.rational_small (by decide)
    exact (Face.point (.lit h) rfl).mem
  | neg _ ih => exact fun g => (ih g).neg
  | sqrt _ hx ih => exact fun g => A₂.root (by rw [Real.sq_sqrt hx]; exact ih g)
  | @fact i n => exact fun _ => (Face.point (.fact n) (by simp)).mem
  | @der i n => exact fun _ => (Face.point (.der n) (by simp)).mem
  | @add i j x y hx hy _ _ | @sub i j x y hx hy _ _ | @mul i j x y hx hy _ _
  | @div i j x y hx hy _ _ _ | @pow i j x y hx hy _ _ _ =>
    intro h
    have := hx.positive
    have := hy.positive
    obtain rfl : i = 1 := by omega
    obtain rfl : j = 1 := by omega
    first
    | exact (Face.sum hx hy).mem
    | rw [sub_eq_add_neg]; exact (Face.sum hx hy.neg).mem
    | exact A₂.factor hx hy (.inl rfl)
    | exact A₂.factor hx hy (.inr (.inl rfl))
    | exact A₂.power hx hy

end ThreeFours

namespace ThreeFours
open QDomain
variable {x y z : ℝ} {a b q : ℚ}

/-- An algebraic output on the exponential part forces a rational exponent. -/
theorem exponent_rat (sc : Schanuel) (u : Atom a) (p : 0 < (a:ℝ)) (n : (a:ℝ) ≠ 1)
    (v : Writes 1 y) (e : |z| = (a:ℝ)^y) (g : IsAlgebraic ℚ z) :
    ∃ r : ℚ, (r:ℝ) = y := by
  by_contra hi
  exact sc.transcendental_rpow p n u.real.one_algebraic v.one_algebraic hi (e ▸ abs_alg g)

theorem Face.radical_or_sum (sc : Schanuel) (h : Face z) (g : IsAlgebraic ℚ z) :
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

theorem Face.rational (sc : Schanuel) (h : Face z) (eq : (q:ℝ) = z) :
    ∃ u, Pair u ∧ |u| = |q| := by
  have lift {u : ℚ} (w : Pair u) (e : (u:ℝ) = (q:ℝ)) : ∃ v, Pair v ∧ |v| = |q| :=
    ⟨u,w,by rw [Rat.cast_injective (α:=ℝ) e]⟩
  by_cases nq : q = 0
  · subst q; exact ⟨_,.der 1,by norm_num [show numDerangements 1=0 by decide]⟩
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
    refine ⟨|q|,.pow u (y:=b) v (by exact_mod_cast p) (abs_nonneg _) ?_,abs_abs q⟩
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_pow,Rat.cast_abs,eq,e,clear_rpow p.le,Rat.cast_zpow]

theorem A₂.shadow (sc : Schanuel) (h : A₂ (q:ℝ)) : Shadow q := by
  obtain ⟨k,w⟩ := h
  obtain ⟨u,v,e⟩ := w.rational sc (Rat.cast_pow q (2^k:ℕ))
  exact ⟨k,u,v,by rwa [← abs_pow]⟩

/-- Only chords and mixed products can be irrational dyadic radicals
at depth zero. A rational base with a one-digit rational exponent has odd
denominator, while a nontrivial dyadic radical has even degree. -/
theorem Face.dyadic (sc : Schanuel) (h : Face z) (iz : Irrational z) (dz : DyadicRoot z) :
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

end ThreeFours

/-! ## A family of target integers -/

/-! The Chinese remainder family. The packed residue is only
a witness. Lean checks the defining formula at each of the 132 moduli. -/
namespace ThreeFours.Family

def tests : List ℕ := [
  7, 11, 13, 17, 19, 23, 31, 37, 41, 43, 53, 61,
  67, 71, 73, 79, 83, 97, 101, 103, 109, 113, 127, 131,
  149, 151, 191, 193, 199, 223, 229, 239, 241, 257, 271, 293,
  307, 311, 313, 331, 337, 353, 373, 397, 401, 409, 433, 449,
  457, 463, 541, 571, 577, 617, 647, 661, 701, 733, 757, 769,
  877, 881, 911, 919, 937, 991, 1087, 1091, 1123, 1153, 1259, 1301,
  1321, 1327, 1429, 1483, 1489, 1511, 1559, 1601, 1709, 1753, 1777, 1861,
  1987, 2113, 2161, 2357, 2381, 2731, 3271, 3331, 3361, 3673, 3701, 4637,
  5297, 5851, 6101, 6121, 6301, 7069, 7561, 8009, 8209, 8779, 8807, 9521,
  9769, 9811, 9929, 11071, 11471, 11779, 11971, 12289, 13567, 16787, 16927, 17317,
  17443, 17551, 17921, 17959, 18041, 18353, 18481, 18701, 18911, 19009, 23801, 25943]

def modulus : ℕ := tests.prod

def residue (p : ℕ) : ℕ :=
  (2 + p/5) ^ ((p - 1) / Nat.gcd (p - 1) (2^24 - 1)) % p

private def packed : ℕ :=
  170755833096207223186373628785290386448754528879303129256809934987536331135973959003838334097025322799625109632343363949067656821892599853515285020528204416950113585634849379539075610622226059660742740857248521532543875716856523985995732607345950345727954714548966607017105335066766351706596968822825701148402493260584277547104228280500992571843548080706956151961293118722017016251999018250810481

private def squareMod (p x : ℕ) : ℕ → ℕ
  | 0 => x % p
  | k+1 => (squareMod p x k)^2 % p

set_option maxHeartbeats 2000000 in
private theorem checked : tests.all (fun p =>
    packed % p == residue p && residue p != 0 &&
    squareMod p (residue p) 24 == residue p) = true := by
  decide +kernel

private theorem packed_spec {p : ℕ} (h : p ∈ tests) :
    packed % p = residue p ∧ residue p ≠ 0 ∧ squareMod p (residue p) 24 = residue p := by
  have hh := List.all_eq_true.mp checked p h
  simpa only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] using hh

def scale (L : ℕ) := 2^L * 59^(1000*L+1)

private theorem coprime (L : ℕ) : (scale L * 354).Coprime modulus :=
  ((Nat.Coprime.pow_left L (show Nat.Coprime 2 modulus by decide +kernel)).mul_left
    (Nat.Coprime.pow_left _ (show Nat.Coprime 59 modulus by decide +kernel))).mul_left
      (by decide +kernel)

/-- Solve directly for the integer, imposing the condition on its multiplier
by requiring equality with the scale modulo 354 times the scale. -/
def N (L : ℕ) : ℕ := Nat.chineseRemainder (coprime L) (scale L) packed

theorem multiplier (L : ℕ) : ∃ c : ℕ, 0 < c ∧ c < 354 * modulus ∧
    c % 354 = 1 ∧ N L = scale L * c := by
  have hs : 0 < scale L := by unfold scale; positivity
  have h : N L ≡ scale L [MOD scale L * 354] :=
    (Nat.chineseRemainder (coprime L) (scale L) packed).property.1
  obtain ⟨c,eq⟩ := (h.dvd_iff (dvd_mul_right (scale L) 354)).mpr (dvd_refl _)
  have hc : c ≡ 1 [MOD 354] := Nat.ModEq.mul_left_cancel' hs.ne' (by
    simpa only [mul_one, ← eq] using h)
  have hr : c % 354 = 1 := hc
  refine ⟨c,by omega,?_,hr,eq⟩
  apply Nat.lt_of_mul_lt_mul_left (a := scale L)
  rw [← eq, ← mul_assoc]
  exact Nat.chineseRemainder_lt_mul (coprime L) (scale L) packed (by positivity)
    (by decide +kernel)

theorem at_test (L : ℕ) {p : ℕ} (h : p ∈ tests) :
    N L % p = residue p ∧ residue p ≠ 0 := by
  have he : N L ≡ packed [MOD modulus] :=
    (Nat.chineseRemainder (coprime L) (scale L) packed).property.2
  have hr : N L % p = packed % p := he.of_dvd (List.dvd_prod h)
  exact ⟨hr.trans (packed_spec h).1,(packed_spec h).2.1⟩

theorem grows (L : ℕ) : L < N L := by
  obtain ⟨c,hc,_,_,e⟩ := multiplier L
  rw [e,scale]
  exact Nat.lt_two_pow_self.trans_le
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hc))

theorem valuations (L : ℕ) :
    (N L).factorization 2 = L ∧ (N L).factorization 59 = 1000*L+1 := by
  obtain ⟨c,hc,_,hr,e⟩ := multiplier L
  have nc : ¬2 ∣ c := by omega
  have nd : ¬59 ∣ c := by omega
  rw [e,scale,Nat.factorization_mul (by positivity) hc.ne',
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    (show Nat.Prime 2 by decide).factorization_self,
    (show Nat.Prime 59 by decide).factorization_self,
    Nat.factorization_eq_zero_of_not_dvd nc,Nat.factorization_eq_zero_of_not_dvd nd,
    Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ 59 by decide),
    Nat.factorization_eq_zero_of_not_dvd (show ¬59 ∣ 2 by decide),mul_zero,mul_one,
    add_zero,zero_add,and_self]

theorem primitive (L : ℕ) : Primitive (N L) :=
  primitive_of_shape (valuations L).1 (valuations L).2

theorem target {L : ℕ} (h : 0 < L) : Target (N L) := by
  obtain ⟨c,hc,_,hr,e⟩ := multiplier L
  have h2 : 2 ∣ N L := by
    rw [e,scale]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 h.ne') _) _
  have h11 : N L % 11 = 5 :=
    (at_test L (p := 11) (by decide)).1.trans (by decide +kernel)
  have h199 : N L % 199 = 162 :=
    (at_test L (p := 199) (by decide)).1.trans (by decide +kernel)
  constructor
  · refine ⟨?_,by omega⟩
    rw [e,scale]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 59 (by omega)) _) _
  · rw [e,scale,mul_comm (2^L)]
    have hb : 59^2 ≤ 59^(1000*L+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (show 444 < 59^2 by decide).trans_le (hb.trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hc)))
  · rw [e,scale]
    have prime : Nat.Prime 3 := by decide
    apply prime.coprime_iff_not_dvd.mp
    exact ((Nat.Coprime.pow_right _ (show Nat.Coprime 3 2 by decide)).mul_right
      (Nat.Coprime.pow_right _ (show Nat.Coprime 3 59 by decide))).mul_right
        (prime.coprime_iff_not_dvd.mpr (by omega))
  · exact Or.inl (by omega)

end ThreeFours.Family

/-! ## The valuation profile of one-digit values -/

/-! A joint abstract domain for the two valuations. Equal 199-adic
levels force equal 59-adic levels, including after any number of
subfactorials on a one-digit expression. -/
namespace ThreeFours.QDomain
open Nat
local instance ql59 : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance ql199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩

abbrev p (x : ℚ) : ℤ := padicValRat 199 x
abbrev r (x : ℚ) : ℤ := padicValRat 59 x

inductive Level : ℤ → ℤ → Prop where
  | low : Level 0 0
  | high {a : ℕ} : Writes 1 a → 265 ≤ a →
      Level (f199 a) (padicValNat 59 a.factorial)

private theorem nat_level {n : ℕ} (w : Writes 1 n) :
    Level (n.factorization 199) (padicValNat 59 n) ∧
      20 * padicValNat 59 n ≤ padicValNat 2 n := by
  by_cases hp : n.factorization 199 ≠ 0 ∨ padicValNat 59 n ≠ 0
  · obtain ⟨a,i,wa,ha,f,g,h⟩ := Cancel.orbit w hp
    rw [f,g,h]
    have hi : padicValNat 2 a.factorial ≤ padicValNat 2 ((Cancel.hop^[i]) a.factorial) :=
      (Cancel.hop_strict ha).monotone (Nat.zero_le i)
    have := Cancel.fact2 a
    have k := Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 59) a
    rw [Nat.factorization_def _ (by decide : Nat.Prime 59)] at k
    exact ⟨.high wa ha,by omega⟩
  push Not at hp
  rw [hp.1,hp.2]
  exact ⟨Level.low,by omega⟩

theorem val_abs (l : ℕ) (x : ℚ) : padicValRat l |x| = padicValRat l x := by
  rcases abs_choice x with e|e <;> simp [e,padicValRat.neg]

theorem profile {x : ℚ} (w : Atom x) : Level (p x) (r x) ∧ 20*r x ≤ padicValRat 2 x := by
  unfold p r
  rw [← val_abs 199,← val_abs 59,← val_abs 2]
  rcases magnitude w with ⟨n,wn,e⟩|e|e|e
  · rw [e,padicValRat.of_nat,padicValRat.of_nat,padicValRat.of_nat,← Nat.factorization_def _ (by norm_num : Nat.Prime 199)]
    exact ⟨(nat_level wn).1, by exact_mod_cast (nat_level wn).2⟩
  all_goals
    rw [e]
    exact ⟨by convert Level.low using 1 <;> decide +kernel, by decide +kernel⟩

theorem level {x : ℚ} (w : Atom x) : Level (p x) (r x) := (profile w).1

theorem two_large {x : ℚ} (w : Atom x) : 20 * r x ≤ padicValRat 2 x := (profile w).2

namespace Level
variable {a b c d : ℤ}

theorem nonneg (h : Level a b) : 0 ≤ a ∧ 0 ≤ b := by cases h <;> omega

/-- Equal first coordinates give equal second coordinates.
Otherwise the order is the same at both primes and the first coordinate more than doubles. -/
theorem compare_levels (x : Level a b) (y : Level c d) :
    (a = c ∧ b = d) ∨ (2*a < c ∧ b < d) ∨ (2*c < a ∧ d < b) := by
  have pos (i : ℕ) (hi : 265 ≤ i) : 0 < f199 i ∧ 0 < padicValNat 59 i.factorial := by
    have := f199_bounds i
    rw [← padicValNat_mul_div_factorial i,padicValNat_factorial_mul]
    omega
  cases x with
  | low =>
    cases y with
    | low => exact .inl ⟨rfl,rfl⟩
    | @high i _ hi => have := pos i hi; omega
  | @high i wi hi =>
    cases y with
    | low => have := pos i hi; omega
    | @high j wj hj =>
      rcases lt_trichotomy i j with l|rfl|l
      · have := seed_gap wi wj hi l; omega
      · exact .inl ⟨rfl,rfl⟩
      · have := seed_gap wj wi hj l; omega

theorem sparse (x : Level a b) (y : Level c d) (lt : a < c) : 2*a < c := by
  have := x.compare_levels y; have := x.nonneg; omega

theorem unique (x : Level a b) (y : Level c d) (eq : a = c) : b = d := by
  have := x.compare_levels y; have := x.nonneg; omega

theorem strict (x : Level a b) (y : Level c d) (lt : a < c) : b < d := by
  have := x.compare_levels y; have := x.nonneg; omega

theorem zero (x : Level a b) (e : a = 0) : b = 0 := x.unique low e

theorem split {e f : ℤ} (x : Level a b) (y : Level c d) (z : Level e f)
    (eq : a + c = e) : b + d = f := by
  rcases (x.nonneg.1).eq_or_lt with h|h
  · have := x.zero h.symm
    have := y.unique z (by omega)
    omega
  rcases (y.nonneg.1).eq_or_lt with g|g
  · have := y.zero g.symm
    have := x.unique z (by omega)
    omega
  have := x.sparse z (by omega)
  have := y.sparse z (by omega)
  omega

end Level

end ThreeFours.QDomain

/-! Backward interpretation of the rational square-root and power rules.
The target multiplicity is an integer linear form in two valuations. -/
namespace ThreeFours.QDomain
local instance qh59 : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance qh199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩

def weight (c : ℕ) (x : ℚ) : ℤ := r x - c * padicValRat 2 x

theorem weight_pow (c : ℕ) (x : ℚ) (m : ℤ) :
    weight c (x^m) = m * weight c x := by
  unfold weight r
  rw [padicValRat.zpow,padicValRat.zpow]
  ring

structure Test (n : ℕ) extends Target n where
  primitive : Primitive n
  bits : 512 ∣ n
  high : 4 ≤ padicValNat 59 n

theorem family_test {L : ℕ} (h : 9 ≤ L) : Test (Family.N L) := by
  refine ⟨Family.target (by omega),Family.primitive L,?_,?_⟩
  case refine_2 =>
    rw [← Nat.factorization_def _ (by decide : Nat.Prime 59),(Family.valuations L).2]
    omega
  obtain ⟨u,_,_,_,e⟩ := Family.multiplier L
  rw [e,Family.scale]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h) _) _

def Hit (n : ℕ) (x : ℚ) : Prop := ∃ k : ℤ, k ≠ 0 ∧ |x| = (n:ℚ)^k

variable {n : ℕ} {x y z : ℚ}

theorem Test.unit_weight (t : Test n) : ∃ c : ℕ, weight c n = 1 := by
  obtain ⟨c,hc⟩ := t.primitive
  use c
  unfold weight r
  rw [padicValRat.of_nat,padicValRat.of_nat,
    ← Nat.factorization_def _ (by decide : Nat.Prime 59),← Nat.factorization_def _ Nat.prime_two,hc]
  push_cast
  ring

theorem Hit.ne (h : Hit n x) (t : Test n) : x ≠ 0 := by
  obtain ⟨k,_,e⟩ := h
  exact abs_ne_zero.mp (e.trans_ne (zpow_ne_zero _ (by exact_mod_cast t.separated.ne_zero)))

theorem Hit.values (h : Hit n x) (t : Test n) : p x = 0 ∧ r x ≠ 0 := by
  obtain ⟨k,hk,e⟩ := h
  have pos : padicValNat 59 n ≠ 0 :=
    (dvd_iff_padicValNat_ne_zero t.separated.ne_zero).mp t.separated.1
  unfold p r
  rw [← val_abs 199,← val_abs 59,e,padicValRat.zpow,padicValRat.zpow,
      padicValRat.of_nat,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd t.separated.2]
  exact ⟨by simp,mul_ne_zero hk (by exact_mod_cast pos)⟩

theorem Hit.not_level (h : Hit n x) (t : Test n) (l : Level (p x) (r x)) : False :=
  (h.values t).2 (l.zero (h.values t).1)

/-- Every rational base whose nonzero rational power is on the target
line already lies on that line. Negative powers include reciprocals. -/
theorem Hit.base (h : Hit n z) (t : Test n) (hx : 0 < x) (hz : 0 ≤ z)
    (e : z^y.den = x^y.num) : Hit n x := by
  obtain ⟨k,hk,hz'⟩ := h
  rw [abs_of_nonneg hz] at hz'
  have eq : x^y.num = (n:ℚ)^(k*(y.den:ℤ)) := by
    rw [zpow_mul,← hz',zpow_natCast,e]
  obtain ⟨c,hc⟩ := t.unit_weight
  have hw := congrArg (weight c) eq
  rw [weight_pow,weight_pow,hc,mul_one] at hw
  have nz : y.num * weight c x ≠ 0 := by
    rw [hw]
    exact mul_ne_zero hk (by exact_mod_cast y.den_pos.ne')
  refine ⟨weight c x,right_ne_zero_of_mul nz,?_⟩
  rw [abs_of_pos hx]
  apply (zpow_left_inj₀ hx.le (by positivity) (left_ne_zero_of_mul nz)).mp
  rw [← zpow_mul,mul_comm (weight c x),hw,eq]

theorem Hit.positive_or_inverse (h : Hit n x) :
    ∃ k : ℕ, 0 < k ∧ (|x| = (n:ℚ)^k ∨ |x| = ((n:ℚ)^k)⁻¹) := by
  obtain ⟨m,hm,e⟩ := h
  cases m with
  | ofNat k => exact ⟨k,Nat.pos_of_ne_zero (fun e => hm (by rw [e]; rfl)),Or.inl (by simpa using e)⟩
  | negSucc k => exact ⟨k+1,by omega,Or.inr (by rwa [zpow_negSucc] at e)⟩

theorem Hit.large (t : Test n) {k : ℕ} (hk : 0 < k) : 444 < (n:ℚ)^k := by
  exact_mod_cast t.large.trans_le (Nat.le_self_pow hk.ne' n)

theorem Hit.integral (h : Hit n x) (t : Test n) (hz : ∃ z : ℤ, 45*x = z) :
    ∃ k : ℕ, 0 < k ∧ |x| = (n:ℚ)^k := by
  obtain ⟨k,hk,eq|eq⟩ := h.positive_or_inverse
  · exact ⟨k,hk,eq⟩
  obtain ⟨z,iz⟩ := hz
  have nz := h.ne t
  have hv : 45*|x| = (z.natAbs:ℚ) := by
    simpa [abs_mul] using congrArg abs iz
  have l : 1 ≤ z.natAbs := by
    have := abs_pos.mpr nz
    by_contra! hsmall
    rw [show z.natAbs = 0 by omega,Nat.cast_zero] at hv
    linarith
  have one : (1:ℚ) ≤ 45*|x| := by rw [hv]; exact_mod_cast l
  have high := Hit.large t hk
  rw [eq,← div_eq_mul_inv,le_div_iff₀ (by linarith : 0 < (n:ℚ)^k)] at one
  linarith

end ThreeFours.QDomain

namespace ThreeFours.QDomain
local instance qpair59 : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance qpair199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
variable {n : ℕ} {x y z : ℚ}

theorem Hit.sum (h : Hit n (x+y)) (t : Test n) (a : Atom x) (b : Atom y) :
    False := by
  obtain ⟨z,e,u,v⟩ := (residue a).add (residue b)
  obtain ⟨k,hk,hx⟩ := h.integral t ⟨z,e⟩
  have high : 512 ∣ n^k := dvd_trans t.bits (dvd_pow_self _ hk.ne')
  have unit : ¬3 ∣ n^k := fun d => t.three ((by decide : Nat.Prime 3).dvd_of_dvd_pow d)
  have he : z.natAbs = 45*(n^k) := by
    have g := congrArg abs e
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℚ) < 45),hx,← Int.cast_abs] at g
    rw [← Int.natCast_natAbs] at g
    exact_mod_cast g.symm
  omega

theorem Hit.unary {m : ℕ} (h : Hit n m) (t : Test n) :
    ∃ k : ℕ, 0 < k ∧ m = n^k := by
  obtain ⟨k,hk,e⟩ := h.integral t ⟨45*m,by push_cast; rfl⟩
  rw [Nat.abs_cast] at e
  exact ⟨k,hk,by exact_mod_cast e⟩

theorem Hit.literal {i : ℕ} (h : Hit n x) (t : Test n) (l : Literal i x) : False := by
  have bounds : (1:ℝ) ≤ 100*|(x:ℝ)| ∧ |(x:ℝ)| ≤ 444 := by
    rcases l with ⟨_,u|u|u⟩|⟨_,u|u|u|u|u⟩|⟨_,u|u|u|u|u|u|u⟩ <;> rw [u] <;> norm_num
  rw [← Rat.cast_abs] at bounds
  obtain ⟨k,hk,e|e⟩ := h.positive_or_inverse
  · have lo : |x| ≤ 444 := by exact_mod_cast bounds.2
    exact (Hit.large t hk).not_ge (e ▸ lo)
  · have low := bounds.1
    have q : (1:ℚ) ≤ 100*|x| := by exact_mod_cast low
    have big := Hit.large t hk
    rw [e,← div_eq_mul_inv,le_div_iff₀ (by linarith : 0 < (n:ℚ)^k)] at q
    linarith

end ThreeFours.QDomain

/-! The three-digit backward transfer. The sole unbounded exponent
remaining at the outside is a power of two recording the root depth. -/
namespace ThreeFours.QDomain
variable {i j n : ℕ} {x y u : ℚ}

def Outer (n : ℕ) (u : ℚ) : Prop :=
  ∃ k : ℕ, |u| = (n:ℚ)^(2^k : ℕ)

theorem Outer.hit (h : Outer n u) : Hit n u := by
  obtain ⟨k,e⟩ := h
  exact ⟨↑(2^k:ℕ),by positivity,by rw [zpow_natCast,e]⟩

def Join (n : ℕ) (x y : ℚ) : Prop :=
  Outer n (x*y) ∨ Outer n (x/y) ∨ Outer n (y/x)

def Cut (n : ℕ) : Prop :=
  ∃ x y : ℚ, Atom x ∧ Shadow y ∧ (Outer n (x+y) ∨ Join n x y)

theorem Join.ne (j : Join n x y) (t : Test n) : x ≠ 0 ∧ y ≠ 0 := by
  constructor <;> rintro rfl <;> rcases j with h|h|h <;> exact h.hit.ne t (by simp)

end ThreeFours.QDomain

namespace ThreeFours.QDomain
open Nat
variable {u : ℚ}

theorem lit_two (h : Literal 2 u) :
    u = 44 ∨ u = 22/5 ∨ u = 11/25 ∨ u = 40/9 ∨ u = 4/9 := by
  rcases h with ⟨g,_⟩|⟨_,e⟩|⟨g,_⟩
  · omega
  · rcases e with g|g|g|g|g
    · left; apply Rat.cast_injective (α := ℝ); push_cast; exact g
    · right; left; apply Rat.cast_injective (α := ℝ); push_cast; exact g
    · right; right; left; apply Rat.cast_injective (α := ℝ); push_cast; exact g
    · right; right; right; left; apply Rat.cast_injective (α := ℝ); push_cast; exact g
    · right; right; right; right; apply Rat.cast_injective (α := ℝ); push_cast; exact g
  · omega

end ThreeFours.QDomain
