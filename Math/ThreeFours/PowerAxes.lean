import Math.ThreeFours.Dilation
import Math.ThreeFours.AlignedSums
import Math.ThreeFours.Residues

set_option autoImplicit false

/-! ## The rational powers of the target as an invariant -/

/-! A property preserved by sign, roots and rational exponentiation.
The exponent in this definition has no digit cost. -/
namespace ThreeFours.QDomain

def Axis (n : ℕ) (x : ℝ) : Prop :=
  ∃ (q : ℚ) (k : ℕ), 0 < k ∧ |x|^(q:ℝ) = (n:ℝ)^k

namespace Axis
variable {n : ℕ} {x y : ℝ} {a : ℚ}

theorem nonzero (h : Axis n x) (hn : 1 < n) : x ≠ 0 ∧ Radical x := by
  obtain ⟨q,k,hk,e⟩ := h
  have ne : (n:ℝ)^k ≠ 1 := (one_lt_pow₀ (by exact_mod_cast hn) hk.ne').ne'
  have nq : q ≠ 0 := by intro z; rw [z,Rat.cast_zero,Real.rpow_zero] at e; exact ne e.symm
  constructor
  · intro z
    rw [z,abs_zero,Real.zero_rpow (by exact_mod_cast nq : (q:ℝ) ≠ 0)] at e
    exact (pow_ne_zero _ (by exact_mod_cast (zero_lt_one.trans hn).ne' : (n:ℝ) ≠ 0)) e.symm
  · apply Radical.of_abs
    apply Radical.of_rpow (abs_nonneg x) nq
    rw [e]
    simpa using Radical.rat ((n:ℚ)^k)

theorem power (h : Axis n x) {d : ℕ} (hd : 0 < d) : Axis n (x^d) := by
  obtain ⟨q,k,hk,e⟩ := h
  refine ⟨q,k*d,Nat.mul_pos hk hd,?_⟩
  rw [abs_pow,← Real.rpow_natCast_mul (abs_nonneg x),mul_comm _ (q:ℝ),
    Real.rpow_mul_natCast (abs_nonneg x),e,pow_mul]

theorem pull {q : ℚ} (p : 0 < x) (h : Axis n (x^(q:ℝ))) : Axis n x := by
  obtain ⟨r,k,hk,e⟩ := h
  refine ⟨q*r,k,hk,?_⟩
  rw [abs_of_pos (Real.rpow_pos_of_pos p _)] at e
  rw [abs_of_pos p,Rat.cast_mul,Real.rpow_mul p.le,e]

theorem rational (h : Axis n (a:ℝ)) (s : TargetScale n) : Hit n a := by
  have na := (h.nonzero s.large).1
  obtain ⟨q,k,hk,e⟩ := h
  have hit : Hit n ((n:ℚ)^k) := ⟨k,by positivity,by rw [abs_of_nonneg (by positivity),zpow_natCast]⟩
  have f : ((n:ℚ)^k)^q.den = |a|^q.num := by
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_pow,Rat.cast_pow,Rat.cast_natCast,← e,clear_rpow (abs_nonneg _),
        Rat.cast_zpow,Rat.cast_abs]
  simpa only [Hit,abs_abs] using s.base hit (abs_pos.mpr (by exact_mod_cast na)) (by positivity) f

/-- At the first rational square of an irrational share, the exponent of n
is odd. An even exponent would make the previous power rational too.
This gives a single square-class obstruction for every target. -/
theorem odd_share (h : Axis n y) (s : TargetScale n) (iy : Irrational y)
    (w : Writes 1 (y*a)) (na : a ≠ 0) :
    ∃ (j : ℕ) (X : ℚ) (m : ℤ), Cancel.PositiveDigit X ∧ Odd m ∧
      X = (n:ℚ)^m * a^(2^(j+1):ℕ) := by
  obtain ⟨j,prev,X,e⟩ := Cancel.first w (iy.mul_ratCast na)
  have digit := Cancel.powered_digit w prev e
  let d := (2^(j+1):ℕ)
  have eq : ((X / a^d : ℚ) : ℝ) = y^d := by
    rw [Rat.cast_div,Rat.cast_pow,e,mul_pow]
    exact mul_div_cancel_right₀ _ (by positivity)
  have ax : Axis n ((X / a^d : ℚ) : ℝ) := by
    rw [eq]; exact h.power (by unfold d; positivity)
  obtain ⟨m,_,em⟩ := ax.rational s
  have pos : 0 < X / a^d := by
    have := digit.1
    exact div_pos this (by unfold d; rw [pow_succ (2:ℕ),pow_mul]; positivity)
  rw [abs_of_pos pos] at em
  have f := (div_eq_iff (pow_ne_zero d na)).mp em
  refine ⟨j,X,m,digit,?_,f⟩
  rcases Int.even_or_odd m with ⟨i,rfl⟩ | odd
  · let r := (n:ℚ)^i * a^(2^j:ℕ)
    have sq : ((y*a)^(2^j:ℕ))^2 = (r:ℝ)^2 := by
      rw [← pow_mul,← pow_succ (2:ℕ),← e,← Rat.cast_pow]
      congr 1
      unfold d at f
      unfold r
      rw [f,zpow_add₀ s.positive.ne',pow_succ (2:ℕ) j,pow_mul,mul_pow,sq ((n:ℚ)^i)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with g|g
    · exact (prev ⟨r,g.symm⟩).elim
    exact (prev ⟨-r,by rw [Rat.cast_neg,g]⟩).elim
  exact odd

/-- A one-digit real magnitude becomes a one-digit rational magnitude
at some dyadic power. The proof stops at the first rational value. -/
theorem digit (w : Writes 1 x) (nx : x ≠ 0) :
    ∃ (j : ℕ) (X : ℚ), Table.Digit X ∧ 0 < X ∧ (X:ℝ) = |x|^(2^j:ℕ) := by
  by_cases ix : Irrational x
  · obtain ⟨j,prev,X,e⟩ := Cancel.first w ix
    have hx := Cancel.powered_digit w prev e
    exact ⟨j+1,X,⟨hx.1.le,hx.2⟩,hx.1,by rw [e,← abs_pow,← e,abs_of_pos (by exact_mod_cast hx.1)]⟩
  obtain ⟨u,rfl⟩ := not_not.mp ix
  have p : 0 < |u| := abs_pos.mpr (by exact_mod_cast nx)
  exact ⟨0,|u|,⟨p.le,by rw [Atom,Rat.cast_abs]; exact w.abs⟩,p,by simp⟩

theorem one (s : TargetScale n) (atom : ∀ {a : ℚ}, Atom a → ¬ Hit n a)
    (w : Writes 1 x) (h : Axis n x) : False := by
  obtain ⟨j,X,hx,_,e⟩ := digit w (h.nonzero s.large).1
  have a : Axis n (X:ℝ) := by rw [e,← abs_pow]; simpa [Axis] using h.power (by positivity : 0 < 2^j)
  exact atom hx.2 (a.rational s)

/-- A nonzero sum on the target axis either has two rational summands,
or the summands are rational shares of an irrational total. -/
theorem sum_cases (s : TargetScale n) (u : Writes 1 x) (v : Writes 1 y)
    (h : Axis n (x+y)) (one : ∀ {z}, Writes 1 z → ¬ Axis n z) :
    (∃ a b : ℚ, Atom a ∧ Atom b ∧ Hit n (a+b)) ∨
    (Irrational (x+y) ∧ ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ a+b = 1 ∧
      x = (x+y)*a ∧ y = (x+y)*b) := by
  obtain ⟨nz,rad⟩ := h.nonzero s.large
  by_cases irr : Irrational (x+y)
  · have nx : x ≠ 0 := fun e => one v (by simpa [e] using h)
    have ny : y ≠ 0 := fun e => one u (by simpa [e] using h)
    have add : x/(x+y)+y/(x+y) = ((1:ℚ):ℝ) := by rw [← add_div,div_self nz,Rat.cast_one]
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (u.one_radical.div rad).rational_sum
      (v.one_radical.div rad) one_ne_zero add
    rw [← ha,← hb] at add
    refine .inr ⟨irr,a,b,?_,?_,by exact_mod_cast add,?_,?_⟩
    · exact_mod_cast ha.trans_ne (div_ne_zero nx nz)
    · exact_mod_cast hb.trans_ne (div_ne_zero ny nz)
    · rw [ha,mul_div_cancel₀ _ nz]
    · rw [hb,mul_div_cancel₀ _ nz]
  obtain ⟨q,hq⟩ := not_not.mp irr
  have nq : q ≠ 0 := by intro e; exact nz (by rw [← hq,e,Rat.cast_zero])
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := u.one_radical.rational_sum v.one_radical nq hq.symm
  exact .inl ⟨a,b,u,v,rational (by rw [Rat.cast_add]; exact h) s⟩

theorem inv (h : Axis n x) : Axis n x⁻¹ := by
  obtain ⟨q,k,hk,e⟩ := h
  exact ⟨-q,k,hk,by rw [abs_inv,Rat.cast_neg,Real.inv_rpow (abs_nonneg _),
    Real.rpow_neg (abs_nonneg _),inv_inv,e]⟩

end Axis
end ThreeFours.QDomain

/-! ## Algebraic powers off the target line -/
namespace ThreeFours
open QDomain

def Sector (n : ℕ) (x : ℝ) : Prop :=
  ∃ a c : ℝ, 0 ≤ a ∧ ¬ Axis n a ∧ IsAlgebraic ℚ a ∧ IsAlgebraic ℚ c ∧ |x| = a^c

variable {x y z : ℝ} {n L k : ℕ}

theorem Sector.plain (a : IsAlgebraic ℚ x) (h : ¬Axis n x) : Sector n x :=
  ⟨|x|,1,abs_nonneg _,by simpa only [Axis,abs_abs],abs_alg a,isAlgebraic_one,
    (Real.rpow_one _).symm⟩

theorem Sector.exponent (h : Sector n y) (sc : Schanuel) {a c : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (aa : IsAlgebraic ℚ a) (ac : IsAlgebraic ℚ c) (hp : IsAlgebraic ℚ (a^(c*y))) :
    ∃ q : ℚ, (q:ℝ) = c*y := by
  by_contra hi
  change Irrational (c*y) at hi
  have nz : c ≠ 0 := left_ne_zero_of_mul hi.ne_zero
  have tr : Transcendental ℚ |y| := by
    intro g
    have ay : IsAlgebraic ℚ y := by
      rcases abs_choice y with u|u <;> rw [u] at g
      · exact g
      simpa using g.neg
    exact sc.transcendental_rpow ha ha1 aa (ac.mul ay) hi hp
  obtain ⟨b,d,p,_,ab,ad,e⟩ := h
  rw [e] at tr
  have hb : 0 < b := p.lt_of_ne (by
    rintro rfl
    by_cases h : d=0
    · exact tr (by rw [h,Real.rpow_zero]; exact isAlgebraic_one)
    exact tr (by rw [Real.zero_rpow h]; exact isAlgebraic_zero))
  have hb1 : b ≠ 1 := by rintro rfl; exact tr (by rw [Real.one_rpow]; exact isAlgebraic_one)
  have id : Irrational d := by
    rintro ⟨q,rfl⟩
    apply tr
    apply IsAlgebraic.of_pow q.den_pos
    rw [clear_rpow p q]
    cases q.num with
    | ofNat n => simpa using ab.pow n
    | negSucc n => simpa [zpow_negSucc] using (ab.pow (n+1)).inv
  rcases abs_choice y with u|u
  · exact sc.scaled_tower ha ha1 aa hb hb1 ab ad id ac nz (by rwa [← e,u])
  exact sc.scaled_tower ha ha1 aa hb hb1 ab ad id ac.neg (neg_ne_zero.mpr nz)
    (by rwa [← e,u,neg_mul_neg])

theorem Sector.avoid (sc : Schanuel) (hn : 1 < n) (hk : 0 < k) (wx : Sector n x)
    (wy : Sector n y ∨ IsAlgebraic ℚ y) : |x|^y ≠ (n:ℝ)^k := by
  intro e
  obtain ⟨a,c,pa,off,aa,ac,f⟩ := wx
  rw [f,← Real.rpow_mul pa] at e
  have nz : a^(c*y) ≠ 0 := by rw [e]; have : 0 < n := zero_lt_one.trans hn; positivity
  have no : a^(c*y) ≠ 1 := by rw [e]; exact (one_lt_pow₀ (by exact_mod_cast hn) hk.ne').ne'
  have pos : 0 < a := by
    rcases pa.eq_or_lt with rfl|p
    · by_cases z : c*y = 0
      · exact (no (by rw [z,Real.rpow_zero])).elim
      exact (nz (Real.zero_rpow z)).elim
    exact p
  have ne : a ≠ 1 := by rintro rfl; exact no (Real.one_rpow _)
  have alg : IsAlgebraic ℚ (a^(c*y)) := by rw [e]; exact (isAlgebraic_natCast _).pow _
  have g : ∃ q : ℚ, (q:ℝ) = c*y := by
    rcases wy with v|v
    · exact v.exponent sc pos ne aa ac alg
    by_contra irr
    exact sc.transcendental_rpow pos ne aa (ac.mul v) irr alg
  obtain ⟨q,r⟩ := g
  exact off ⟨q,k,hk,by rw [abs_of_nonneg pa,r,e]⟩

/-- Exclude rational atoms, literals, factorials, derangements, sums and
scaled atoms. The other rational points and both orders of the last power
then follow uniformly, including arbitrary square-root depths. -/
structure AxisExclusion {n : ℕ} (s : TargetScale n) : Prop where
  atom : ∀ {a : ℚ}, Atom a → ¬ Hit n a
  literal : ∀ {a : ℚ}, Literal 2 a → ¬ Hit n a
  unary : ∀ {k : ℕ}, 0 < k → ∀ m : ℕ, m.factorial ≠ n^k ∧ numDerangements m ≠ n^k
  sum : ∀ {x y}, Writes 1 x → Writes 1 y → ¬Axis n (x+y)
  scale : ∀ {x z} {a : ℚ}, Writes 1 x → Atom a → Factor x a z → ¬Axis n z

variable {s : TargetScale n}

theorem AxisExclusion.point (avoid : AxisExclusion s) {a : ℚ} (w : Pair a)
    (h : Axis n (a:ℝ)) : False := by
  have v := h.rational s
  cases w with
  | lit l => exact avoid.literal l v
  | fact m => obtain ⟨k,hk,e⟩ := v.unary s.large; exact (avoid.unary hk m).1 e
  | der m => obtain ⟨k,hk,e⟩ := v.unary s.large; exact (avoid.unary hk m).2 e
  | sum a b => exact avoid.sum a b (by rw [Rat.cast_add] at h; exact h)
  | mul a b => exact avoid.scale a b (.inl (Rat.cast_mul _ _)) h
  | div a b _ => exact avoid.scale a b (.inr (.inl (Rat.cast_div _ _))) h
  | pow a b p g e => exact avoid.atom a (s.base v p g e)

theorem AxisExclusion.faceSector (avoid : AxisExclusion s) (h : Face z) : Sector n z := by
  cases h with
  | @point z q u e =>
    have a : Radical z := Radical.of_abs (by rw [e,← Rat.cast_abs]; exact Radical.rat _)
    exact Sector.plain a.algebraic (fun w => avoid.point u (by simpa only [Axis,e] using w))
  | sum u v => exact Sector.plain (u.one_algebraic.add v.one_algebraic) (avoid.sum u v)
  | scale u v f =>
    apply Sector.plain _ (avoid.scale u v f)
    have a := u.one_radical
    have b := v.real.one_radical
    rcases f with rfl|rfl|rfl
    · exact (a.mul b).algebraic
    · exact (a.div b).algebraic
    exact (b.div a).algebraic
  | power u p _ v e =>
    exact ⟨_,_,p.le,Axis.one s avoid.atom u.real,u.real.one_algebraic,v.one_algebraic,e⟩

theorem AxisExclusion.sector (avoid : AxisExclusion s) (w : A₂ x) : Sector n x := by
  obtain ⟨j,f⟩ := w
  obtain ⟨b,c,p,h,a,g,e⟩ := avoid.faceSector f
  let d := (2^j:ℕ)
  have dp : 0 < d := by unfold d; positivity
  have nd : (d:ℝ) ≠ 0 := by positivity
  refine ⟨b,c*(d:ℝ)⁻¹,p,h,a,g.mul (isAlgebraic_natCast _).inv,?_⟩
  apply (pow_left_inj₀ (abs_nonneg _) (Real.rpow_nonneg p _) dp.ne').mp
  rw [← Real.rpow_mul_natCast p,mul_assoc,inv_mul_cancel₀ nd,mul_one,← e,abs_pow]

theorem AxisExclusion.powers (avoid : AxisExclusion s) (sc : Schanuel)
    (wx : Writes 1 x) (wy : A₂ y) (hk : 0 < k) :
    |x|^y ≠ (n:ℝ)^k ∧ |y|^x ≠ (n:ℝ)^k := by
  have sx := Sector.plain wx.one_algebraic (Axis.one s avoid.atom wx)
  have sy := avoid.sector wy
  exact ⟨Sector.avoid sc s.large hk sx (.inl sy),Sector.avoid sc s.large hk sy (.inr wx.one_algebraic)⟩

end ThreeFours
