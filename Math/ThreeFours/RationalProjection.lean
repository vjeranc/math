import Math.ThreeFours.NormalForms

/-!
# An exact rational projection for two fours

This refines the two-digit analysis in `Math.ThreeFours.Family`.
`Inner` records a two-four expression for each factorial or derangement
input, so the projection can be inverted.
-/
namespace ThreeFours.NormalForms
open QDomain
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem wzero : Writes 2 ((0:ℕ):ℝ) := by simpa using four.sub four
private theorem wone : Writes 2 ((1:ℕ):ℝ) := by simpa using four.div four (by norm_num)

inductive Layer : ℝ → Prop where
  | point {x : ℝ} {a : ℚ} : Inner a → |x| = |(a:ℝ)| → Layer x
  | sum {x y : ℝ} : Writes 1 x → Writes 1 y → Layer (x+y)
  | scale {x z : ℝ} {b : ℚ} : Writes 1 x → Atom b → Factor x b z → Layer z
  | power {z y : ℝ} {a : ℚ} : Atom a → 0 < (a:ℝ) → (a:ℝ) ≠ 1 → Writes 1 y →
      |z| = (a:ℝ)^y → Layer z

def Surface (x : ℝ) : Prop := ∃ k : ℕ, Layer (x^(2^k:ℕ))

variable {x y z : ℝ} {a b : ℚ}

theorem Layer.neg (h : Layer x) : Layer (-x) := by
  cases h with
  | point p e => exact .point p (by rwa [abs_neg])
  | sum u v => rw [neg_add]; exact .sum u.neg v.neg
  | scale u v f => exact .scale u.neg v f.neg_left
  | power u p n v e => exact .power u p n v (by rwa [abs_neg])

theorem Layer.mem (h : Layer x) : Surface x := ⟨0,by simpa⟩

theorem Surface.neg (h : Surface x) : Surface (-x) := by
  obtain ⟨k,w⟩ := h
  cases k with
  | zero => simp only [pow_zero,pow_one] at w; exact w.neg.mem
  | succ k => exact ⟨k+1,by rwa [pow_succ',pow_mul,neg_sq,← pow_mul,← pow_succ']⟩

theorem Surface.root (h : Surface (x^2)) : Surface x := by
  obtain ⟨k,w⟩ := h
  exact ⟨k+1,by rwa [pow_succ',pow_mul]⟩

/-- Move through the common root depth until one coordinate is rational. -/
theorem Surface.factor (hx : Writes 1 x) (hy : Writes 1 y) (f : Factor x y z) : Surface z := by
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

theorem Surface.power (hx : Writes 1 x) (hy : Writes 1 y) : Surface (|x|^y) := by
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
    have unit : Surface 1 := (Layer.point (.fact 0 wzero) (by norm_num : |(1:ℝ)| = |((Nat.factorial 0:ℚ):ℝ)|)).mem
    by_cases z : |x| = 0
    · rw [z]
      by_cases h : y = 0
      · rwa [h,Real.rpow_zero]
      rw [Real.zero_rpow h]
      exact (Layer.point (.der 1 wone) (by norm_num [show numDerangements 1=0 by decide])).mem
    by_cases o : |x| = 1
    · rwa [o,Real.one_rpow]
    obtain ⟨b,hb⟩ := not_not.mp ix
    have pb := (abs_nonneg x).lt_of_ne (Ne.symm z)
    exact (Layer.power (a:=b) (by rw [Atom,hb]; exact hx.abs) (by rwa [hb]) (by rwa [hb])
      hy (by rw [hb,abs_of_pos (Real.rpow_pos_of_pos pb _)])).mem

/-- The only induction over the grammar at grade two. -/
theorem surface {i : ℕ} (w : Writes i x) : i = 2 → Surface x := by
  induction w with
  | lit h =>
    rintro rfl
    obtain ⟨q,rfl⟩ := h.rational_small (by decide)
    exact (Layer.point (.lit h) rfl).mem
  | neg _ ih => exact fun g => (ih g).neg
  | sqrt _ hx ih => exact fun g => Surface.root (by rw [Real.sq_sqrt hx]; exact ih g)
  | @fact i n h _ => rintro rfl; exact (Layer.point (.fact n h) (by simp)).mem
  | @der i n h _ => rintro rfl; exact (Layer.point (.der n h) (by simp)).mem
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
    | exact Surface.power hx hy

variable {q : ℚ}
theorem Layer.rational (sc : Schanuel) (h : Layer z) (eq : (q:ℝ) = z) :
    ∃ u, Inner u ∧ |u| = |q| := by
  have lift {u : ℚ} (w : Inner u) (e : (u:ℝ) = (q:ℝ)) : ∃ v, Inner v ∧ |v| = |q| :=
    ⟨u,w,by rw [Rat.cast_injective (α:=ℝ) e]⟩
  by_cases nq : q = 0
  · subst q; exact ⟨_,.der 1 wone,by norm_num [show numDerangements 1=0 by decide]⟩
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

theorem Surface.shadow (sc : Schanuel) (h : Surface (q:ℝ)) : Projection q := by
  obtain ⟨k,w⟩ := h
  obtain ⟨u,v,e⟩ := w.rational sc (Rat.cast_pow q (2^k:ℕ))
  exact ⟨k,u,v,by rwa [← abs_pow]⟩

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

theorem Layer.toFace (h : Layer z) : Face z := by
  cases h with
  | point u e => exact .point u.toPair e
  | sum u v => exact .sum u v
  | scale u v f => exact .scale u v f
  | power u p n v e => exact .power u p n v e

theorem Layer.dyadic (sc : Schanuel) (h : Layer z) (iz : Irrational z) (dz : DyadicRoot z) :
    (∃ u v : ℝ, Writes 1 u ∧ Writes 1 v ∧ z = u+v) ∨
    (∃ (u : ℝ) (b : ℚ), Writes 1 u ∧ Atom b ∧ Factor u b z) :=
  h.toFace.dyadic sc iz dz

theorem Surface.abs {x : ℝ} (w : Surface x) : Surface |x| := by
  rcases abs_choice x with h|h
  · rwa [h]
  rw [h]; exact w.neg

variable {n k : ℕ}

private theorem rational_factor (sc : Schanuel) (hx : Atom a) (hy : Surface (b:ℝ))
    (f : Factor a b ((n:ℝ)^(2^k:ℕ))) : Split n := by
  refine .inl ⟨a,b,hx,hy.shadow sc,.inr ?_⟩
  have lift {u : ℚ} (e : (n:ℝ)^(2^k:ℕ) = (u:ℝ)) : Outer n u :=
    ⟨k,by rw [show u=(n:ℚ)^(2^k:ℕ) by exact_mod_cast e.symm,abs_of_nonneg (by positivity)]⟩
  rcases f with f|f|f
  · exact .inl (lift (by rwa [Rat.cast_mul]))
  · exact .inr (.inl (lift (by rwa [Rat.cast_div])))
  · exact .inr (.inr (lift (by rwa [Rat.cast_div])))

/-- In a multiplicative translate, the rational coordinate of a mixed
product can change sides. The remaining two factors still belong to Surface. -/
theorem dilate (sc : Schanuel) (hn : n ≠ 0) (hx : Writes 1 x) (hy : Surface y)
    (f : Factor x y ((n:ℝ)^(2^k:ℕ))) : Split n := by
  obtain ⟨j,w⟩ := hy
  induction j using Nat.strong_induction_on generalizing k x y with
  | h j ih =>
    have nz : (n:ℝ)^(2^k:ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn)
    have r : ∃ q : ℚ, (q:ℝ) = (n:ℝ)^(2^k:ℕ) := ⟨(n:ℚ)^(2^k:ℕ),by simp⟩
    by_cases ix : Irrational x
    · have iy : Irrational y := fun v => ix ((f.rat_iff nz r).mpr v)
      cases j with
      | succ j =>
        rw [pow_succ',pow_mul] at w
        exact ih j (by omega) (k:=k+1) (hx.one_square ix)
          (by rw [pow_succ (2:ℕ) k,pow_mul]; exact f.sq) w
      | zero =>
        simp only [pow_zero,pow_one] at w
        have hd := (f.isolate nz).swap.dyadic hx.one_dyadic r
        have mix {a : ℝ} {b : ℚ} (ha : Writes 1 a) (hb : Atom b) (g : Factor a b y) :
            Split n := by
          obtain ⟨d,u,v⟩ := f.regroup nz g
          obtain ⟨c,rfl⟩ := (v.rat_iff nz r).mpr ⟨b,rfl⟩
          exact rational_factor sc hb (Surface.factor hx ha u) v.swap
        have single (v : Writes 1 y) : Split n :=
          mix v (b:=1) (by simpa [Atom] using one_digit_one) (.inl (by simp))
        rcases w.dyadic sc iy hd with ⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,g⟩
        · subst y
          by_cases na : a = 0
          · exact single (by simpa [na] using hb)
          by_cases nb : b = 0
          · exact single (by simpa [nb] using ha)
          have ra := ha.one_radical
          have rb := hb.one_radical
          have irr {u v : ℝ} (hu : Radical u) (hv : Radical v) (nu : u ≠ 0)
              (eq : a+b = u+v) : Irrational u := by
            obtain ⟨⟨p,hp⟩,_⟩ := (hu.div hd.radical).rational_sum (hv.div hd.radical)
              (r := 1) one_ne_zero (by rw [← add_div,← eq,div_self iy.ne_zero,Rat.cast_one])
            have np : p ≠ 0 := by
              intro h
              rw [h,Rat.cast_zero] at hp
              exact div_ne_zero nu iy.ne_zero hp.symm
            rw [(div_eq_iff iy.ne_zero).mp hp.symm]
            exact iy.ratCast_mul np
          exact .inr ⟨k,x,a+b,hx,ix,⟨iy,a,b,ha,hb,irr ra rb na rfl,irr rb ra nb (add_comm _ _),
            rfl,ra.ratio_of_sum rb hd.radical iy.ne_zero⟩,f⟩
        exact mix ha hb g
    obtain ⟨b,rfl⟩ := (f.rat_iff nz r).mp (not_not.mp ix)
    obtain ⟨a,rfl⟩ := not_not.mp ix
    exact rational_factor sc (a:=a) (b:=b) hx ⟨j,w⟩ f

theorem Inner.writes (g : Inner q) : Writes 2 (q:ℝ) := by
  cases g with
  | lit t => exact .lit t
  | fact _ w => rw [Rat.cast_natCast]; exact w.fact
  | der _ w => rw [Rat.cast_natCast]; exact w.der
  | sum u v => rw [Rat.cast_add]; exact u.real.add v.real
  | mul u v => rw [Rat.cast_mul]; exact u.real.mul v.real
  | div u v e => rw [Rat.cast_div]; exact u.real.div v.real (by exact_mod_cast e)
  | @pow a b _ u v ha hc e =>
    have pos := (Rat.cast_pos (K := ℝ)).mpr ha
    have eq : (q:ℝ) = (a:ℝ)^(b:ℝ) := by
      apply (pow_left_inj₀ (Rat.cast_nonneg.mpr hc) (Real.rpow_nonneg pos.le _)
        b.den_pos.ne').mp
      rw [clear_rpow pos.le]
      exact_mod_cast e
    rw [eq]
    simpa only [abs_of_pos pos] using u.real.pow v.real (.inl pos)

theorem descend {i : ℕ} (h : Writes i (x^(2^k:ℕ))) (hx : 0 ≤ x) : Writes i x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,pow_mul] at h
    apply ih
    simpa only [Real.sqrt_sq (pow_nonneg hx (2^k:ℕ))] using h.sqrt (sq_nonneg _)

end ThreeFours.NormalForms
