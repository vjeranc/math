import Math.ThreeFours.Dilation
import Math.ThreeFours.Growth

set_option autoImplicit false

/-! ## The rational powers of the target as an invariant -/

/-! A property preserved by sign, roots and rational exponentiation.
The exponent in this definition has no digit cost. -/
namespace ThreeFours.QDomain

def Axis (n : ℕ) (x : ℝ) : Prop :=
  ∃ (q : ℚ) (k : ℕ), 0 < k ∧ |x|^(q:ℝ) = (n:ℝ)^k

namespace Axis
open Table
variable {n L k s : ℕ} {x y : ℝ} {a b : ℚ}
local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩

theorem nonzero (h : Axis n x) (t : Test n) : x ≠ 0 ∧ Radical x := by
  obtain ⟨q,k,hk,e⟩ := h
  have ne : (n:ℝ)^k ≠ 1 := by exact_mod_cast (t.separated.pow hk).ne_one
  have nq : q ≠ 0 := by intro z; rw [z,Rat.cast_zero,Real.rpow_zero] at e; exact ne e.symm
  constructor
  · intro z
    rw [z,abs_zero,Real.zero_rpow (by exact_mod_cast nq : (q:ℝ) ≠ 0)] at e
    exact (pow_ne_zero _ (by exact_mod_cast t.separated.ne_zero : (n:ℝ) ≠ 0)) e.symm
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

theorem rational (h : Axis n (a:ℝ)) (t : Test n) : Hit n a := by
  have na := (h.nonzero t).1
  obtain ⟨q,k,hk,e⟩ := h
  have hit : Hit n ((n:ℚ)^k) := ⟨k,by positivity,by rw [abs_of_nonneg (by positivity),zpow_natCast]⟩
  have f : ((n:ℚ)^k)^q.den = |a|^q.num := by
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_pow,Rat.cast_pow,Rat.cast_natCast,← e,clear_rpow (abs_nonneg _),
        Rat.cast_zpow,Rat.cast_abs]
  simpa only [Hit,abs_abs] using hit.base t (abs_pos.mpr (by exact_mod_cast na)) (by positivity) f

/-- A one-digit real magnitude becomes a one-digit rational magnitude
at some dyadic power. The proof stops at the first rational value. -/
theorem digit (w : Writes 1 x) (nx : x ≠ 0) :
    ∃ (j : ℕ) (X : ℚ), Digit X ∧ 0 < X ∧ (X:ℝ) = |x|^(2^j:ℕ) := by
  obtain ⟨j,r,e⟩ := w.abs.one_dyadic
  induction j generalizing x with
  | zero =>
    simp only [pow_zero,pow_one] at e
    have p : 0 < r := by exact_mod_cast (show 0 < (r:ℝ) by rw [e]; exact abs_pos.mpr nx)
    exact ⟨0,r,⟨p.le,by rw [Atom,e]; exact w.abs⟩,p,by simpa using e⟩
  | succ j ih =>
    by_cases h : Irrational x
    · rw [pow_succ',pow_mul,sq_abs] at e
      obtain ⟨m,X,hx,pos,g⟩ := ih (w.one_square h) (pow_ne_zero _ nx)
        (by rwa [abs_of_nonneg (sq_nonneg _)])
      exact ⟨m+1,X,hx,pos,by rwa [pow_succ',pow_mul,sq_abs,← abs_of_nonneg (sq_nonneg x)]⟩
    obtain ⟨u,rfl⟩ := not_not.mp h
    have p : 0 < |u| := abs_pos.mpr (by exact_mod_cast nx)
    exact ⟨0,|u|,⟨p.le,by rw [Atom,Rat.cast_abs]; exact w.abs⟩,p,by simp⟩

theorem one (t : Test n) (w : Writes 1 x) (h : Axis n x) : False := by
  obtain ⟨j,X,hx,_,e⟩ := digit w (h.nonzero t).1
  have a : Axis n (X:ℝ) := by rw [e,← abs_pow]; simpa [Axis] using h.power (by positivity : 0 < 2^j)
  exact (a.rational t).not_level t (level hx.2)

end Axis
end ThreeFours.QDomain

namespace ThreeFours.QDomain.Axis
open Table Growth
variable {n L : ℕ} {x y z : ℝ} {X Y : ℚ}

theorem inv (h : Axis n x) : Axis n x⁻¹ := by
  obtain ⟨q,k,hk,e⟩ := h
  exact ⟨-q,k,hk,by rw [abs_inv,Rat.cast_neg,Real.inv_rpow (abs_nonneg _),
    Real.rpow_neg (abs_nonneg _),inv_inv,e]⟩

end ThreeFours.QDomain.Axis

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

theorem Sector.excludes (sc : Schanuel) (t : Test n) (hk : 0 < k)
    (wx : Sector n x) (wy : Sector n y) : |x|^y ≠ (n:ℝ)^k := by
  intro e
  have u := t.separated.pow hk
  obtain ⟨a,c,pa,off,aa,ac,f⟩ := wx
  rw [f,← Real.rpow_mul pa] at e
  have nz : a^(c*y) ≠ 0 := by rw [e]; exact_mod_cast u.ne_zero
  have no : a^(c*y) ≠ 1 := by rw [e]; exact_mod_cast u.ne_one
  have pos : 0 < a := by
    rcases pa.eq_or_lt with rfl|p
    · by_cases z : c*y = 0
      · exact (no (by rw [z,Real.rpow_zero])).elim
      exact (nz (Real.zero_rpow z)).elim
    exact p
  have ne : a ≠ 1 := by rintro rfl; exact no (Real.one_rpow _)
  obtain ⟨q,r⟩ := wy.exponent sc pos ne aa ac (by rw [e]; exact (isAlgebraic_natCast _).pow _)
  exact off ⟨q,k,hk,by rw [abs_of_nonneg pa,r,e]⟩

end ThreeFours
