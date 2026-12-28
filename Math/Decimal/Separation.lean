import Math.Decimal.Valuations
import Math.Decimal.Targets
import Math.Decimal.Magnitudes

set_option autoImplicit false

namespace ThreeFours.Decimal
open Nat
variable {a b n m : ℕ} {x y : ℝ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Two projections of the same magnitude in units of 1/90. -/
structure Mark (a : ℕ) : Prop where
  res : a%M ∈ marks
  level : Level (a.factorization 31) (a.factorization 71)

theorem Base.read (w : Base x) : ∃ a : ℕ, Mark a ∧ 90*x = a := by
  rcases w with ⟨i,u,rfl⟩|⟨d,k,h,l,f⟩
  · refine ⟨90*i,⟨?_,?_⟩,by simp⟩
    · have good : ∀ s ∈ [0,1,2,3] ++ states, 90*s % M ∈ marks := by decide +kernel
      have mem : i%M ∈ [0,1,2,3] ++ states := by
        by_cases g : 4 ≤ i
        · exact List.mem_append_right _ (u.res g)
        exact List.mem_append_left _ (by interval_cases i <;> decide)
      rw [← (show 90 * (i % M) % M = 90 * i % M from (mod_modEq i M).mul_left 90)]
      exact good _ mem
    by_cases z : i=0
    · subst i; simpa using Level.zero
    rw [Nat.factorization_mul (by decide) z,Finsupp.add_apply,Finsupp.add_apply,
      factorization_eq_zero_of_not_dvd (by decide : ¬31 ∣ 90),
      factorization_eq_zero_of_not_dvd (by decide : ¬71 ∣ 90),zero_add,zero_add]
    exact u.level
  have sm : ∀ j : Fin 11, 9*j.val % M ∈ marks := by decide +kernel
  have sm' : ∀ j : Fin 10, 10*j.val % M ∈ marks := by decide +kernel
  have low {c : ℕ} (u : c ≤ 10) (v : c ≠ 0) : Level (c.factorization 31) (c.factorization 71) := by
    rw [factorization_eq_zero_of_not_dvd (by omega : ¬31 ∣ c),
        factorization_eq_zero_of_not_dvd (by omega : ¬71 ∣ c)]
    exact Level.zero
  have low' {c : ℕ} (u : c ≤ 10) : Level (c.factorization 31) (c.factorization 71) := by
    by_cases z : c=0
    · subst c; simpa using Level.zero
    exact low u z
  have scale {c d : ℕ} (u : c ≤ 10) (v : d ≤ 10) :
      Level ((c*d).factorization 31) ((c*d).factorization 71) := by
    by_cases h : c=0 ∨ d=0
    · rw [Nat.mul_eq_zero.mpr h]; simpa using Level.zero
    push Not at h
    rw [Nat.factorization_mul h.1 h.2,Finsupp.add_apply,Finsupp.add_apply,
        factorization_eq_zero_of_not_dvd (by omega : ¬31 ∣ c),
        factorization_eq_zero_of_not_dvd (by omega : ¬71 ∣ c),zero_add,zero_add]
    exact low' v
  rcases h with rfl|rfl <;> norm_num at f
  · exact ⟨10*k,⟨sm' ⟨k,by omega⟩,scale (by decide) (by omega)⟩,by push_cast; linarith⟩
  · exact ⟨9*k,⟨sm ⟨k,by omega⟩,scale (by decide) (by omega)⟩,by push_cast; linarith⟩

theorem Goal.val (h : Goal n) : n.factorization 31 = 0 ∧ n.factorization 71 ≠ 0 := by
  have H := h.large
  have g := (Nat.factorization_le_iff_dvd (by decide) (by omega : n ≠ 0)).mpr h.props.1 71
  rw [(show Nat.Prime 71 by decide).factorization_self] at g
  exact ⟨factorization_eq_zero_of_not_dvd h.props.2.1,by omega⟩

theorem Goal.no_div (h : Goal n) (u : Mark a) (v : Mark b) (nb : b ≠ 0)
    (e : a = b*n) : False := by
  have H := h.large
  have l := u.level
  rw [e,Nat.factorization_mul nb (by omega),Finsupp.add_apply,Finsupp.add_apply,h.val.1,add_zero] at l
  exact h.val.2 (by have := l.unique v.level; omega)

theorem Goal.no_mul (h : Goal n) (u : Mark a) (v : Mark b) (na : a ≠ 0) (nb : b ≠ 0)
    (e : a*b = 8100*n) : False := by
  have H := h.large
  have val (p : ℕ) (g : ¬ p ∣ 8100) :
      a.factorization p + b.factorization p = n.factorization p := by
    have q := congrArg (fun t : ℕ => t.factorization p) e
    simpa only [Nat.factorization_mul na nb,Nat.factorization_mul (by decide : 8100 ≠ 0)
      (by omega : n ≠ 0),Finsupp.add_apply,factorization_eq_zero_of_not_dvd g,zero_add] using q
  have s := val 31 (by decide)
  have t := val 71 (by decide)
  have x := u.level
  have y := v.level
  have := h.val.1
  rw [show a.factorization 31 = 0 by omega] at x
  rw [show b.factorization 31 = 0 by omega] at y
  have j := x.unique Level.zero
  have k := y.unique Level.zero
  exact h.val.2 (by omega)

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance : Fact (Nat.Prime 71) := ⟨by decide⟩

theorem Goal.no_power (h : Goal n) (u : Mark a) (na : a ≠ 0) {j : ℤ} (hm : 0 < m)
    (e : ((a:ℚ)/90)^j = (n:ℚ)^m) : False := by
  have val (p : ℕ) [hp : Fact p.Prime] (g : padicValRat p 90 = 0) :
      j * (a.factorization p:ℤ) = m * (n.factorization p:ℤ) := by
    have f := congrArg (padicValRat p) e
    rw [padicValRat.zpow,padicValRat.div (by exact_mod_cast na) (by norm_num),g,sub_zero,
        padicValRat.pow,padicValRat.of_nat,padicValRat.of_nat,
        ← Nat.factorization_def _ hp.out,← Nat.factorization_def _ hp.out] at f
    exact f
  have v := val 31 (by decide +kernel)
  have w := val 71 (by decide +kernel)
  rw [h.val.1,Nat.cast_zero,mul_zero] at v
  have nz : j * (a.factorization 71:ℤ) ≠ 0 :=
    w.trans_ne (mul_ne_zero (by positivity) (by exact_mod_cast h.val.2))
  have l := u.level
  have az : a.factorization 31 = 0 := by exact_mod_cast (_root_.mul_eq_zero.mp v).resolve_left (left_ne_zero_of_mul nz)
  rw [az] at l
  exact right_ne_zero_of_mul nz (by exact_mod_cast l.unique Level.zero)

end ThreeFours.Decimal

namespace ThreeFours.Decimal
variable {x y : ℝ} {a b k n : ℕ}
set_option maxHeartbeats 6000000

/-! Returning from real operations to the two projections. -/

theorem Goal.sum (t : Goal n) (u : Atom x) (v : Atom y) (e : |x+y| = (n:ℝ)) : False := by
  have hn : 0 < n := (by have := t.large; omega)
  obtain ⟨r,nr,er⟩ : ∃ r : ℚ, r ≠ 0 ∧ x+y=(r:ℝ) := by
    rcases abs_choice (x+y) with f|f <;> rw [f] at e
    · exact ⟨n,by positivity,by simpa using e⟩
    exact ⟨-(n:ℚ),by simp [hn.ne'],by push_cast; linarith⟩
  obtain ⟨rx,ry⟩ := u.radical.rational_sum v.radical nr er
  obtain ⟨a,ma,ea⟩ := (u.base rx).read
  obtain ⟨b,mb,eb⟩ := (v.base ry).read
  have f : (a:ℝ)+b=90*n ∨ (a:ℝ)+90*n=b ∨ (b:ℝ)+90*n=a := by
    have ax := abs_nonneg x
    have ay := abs_nonneg y
    rcases abs_choice x with p|p <;> rcases abs_choice y with q|q <;>
      rcases abs_choice (x+y) with s|s <;> rw [p] at ea ax <;> rw [q] at eb ay <;>
      rw [s] at e <;> first | left; linarith | right; left; linarith | right; right; linarith
  rcases f with f|f|f
  · exact (t.no_sum ma.res mb.res).1 (by exact_mod_cast f)
  · exact (t.no_sum ma.res mb.res).2 (by exact_mod_cast f)
  exact (t.no_sum mb.res ma.res).2 (by exact_mod_cast f)

private theorem read_ne (nx : x ≠ 0) (e : 90*|x| = (a:ℝ)) : a ≠ 0 := by
  rintro rfl
  exact nx (by simpa using e)

theorem Goal.factors (t : Goal n) (u : Atom x) (v : Atom y) (f : Factor x y (n:ℝ)) : False := by
  obtain ⟨k,g⟩ := u
  induction k using Nat.strong_induction_on generalizing n x y with
  | h k ih =>
    have nz : (n:ℝ) ≠ 0 := by have := t.large; exact_mod_cast (show n ≠ 0 by omega)
    have same := f.rat_iff nz ⟨n,by simp⟩
    by_cases ix : Irrational x
    · have iy : Irrational y := fun h => ix (same.mpr h)
      cases k with
      | zero =>
        simp only [pow_zero,pow_one] at g
        rcases abs_choice x with e|e <;> rw [e] at g
        · exact ix g.rat
        exact ix.neg g.rat
      | succ k =>
        rw [pow_succ',pow_mul,← abs_pow] at g
        exact ih k (by omega) t.square (v.square iy) (by rw [Nat.cast_pow]; exact f.sq) g
    obtain ⟨nx,ny⟩ := f.nz nz
    have rx : ∃ q : ℚ, (q:ℝ)=x := not_not.mp ix
    obtain ⟨a,ma,ea⟩ := ((show Atom x from ⟨k,g⟩).base rx).read
    obtain ⟨b,mb,eb⟩ := (v.base (same.mp rx)).read
    have na := read_ne nx ea
    have nb := read_ne ny eb
    rcases f with f|f|f
    · have r : (n:ℝ)=|x| * |y| := by rw [← abs_mul,← f,Nat.abs_cast]
      apply t.no_mul ma mb na nb
      exact_mod_cast (show (a:ℝ)*b=8100*n by rw [←ea,←eb,r]; ring)
    · have r : |x| = n*|y| := by rw [← (eq_div_iff ny).mp f,abs_mul,Nat.abs_cast]
      apply t.no_div ma mb nb
      exact_mod_cast (show (a:ℝ)=b*n by rw [←ea,←eb,r]; ring)
    have r : |y| = n*|x| := by rw [← (eq_div_iff nx).mp f,abs_mul,Nat.abs_cast]
    apply t.no_div mb ma na
    exact_mod_cast (show (b:ℝ)=a*n by rw [←ea,←eb,r]; ring)

theorem Goal.power (t : Goal n) (sc : Schanuel) (u : Atom x) (v : Atom y)
    (e : |x|^y = (n:ℝ)) : False := by
  have big : 1 < (n:ℝ) := by have := t.large; exact_mod_cast (show 1 < n by omega)
  have nx : |x| ≠ 0 := by
    intro z
    by_cases hy : y = 0
    · rw [hy,Real.rpow_zero] at e; linarith
    rw [z,Real.zero_rpow hy] at e
    linarith
  have ne : |x| ≠ 1 := by intro h; rw [h,Real.one_rpow] at e; linarith
  by_cases iy : Irrational y
  · exact sc.transcendental_rpow (lt_of_le_of_ne (abs_nonneg x) (Ne.symm nx)) ne
      u.abs.radical.algebraic v.radical.algebraic iy (by rw [e]; exact isAlgebraic_natCast _)
  obtain ⟨q,rfl⟩ := not_not.mp iy
  obtain ⟨k,g⟩ := u
  obtain ⟨a,m,ha⟩ := g.read
  have na : a ≠ 0 := by
    rintro rfl
    exact nx (by simpa [abs_eq_zero] using ha)
  apply t.no_power m na (j:=q.num) (m:=q.den*(2^k:ℕ)) (Nat.mul_pos q.den_pos (by positivity))
  apply Rat.cast_injective (α:=ℝ)
  have cast : ((a/90:ℚ):ℝ)=|x|^(2^k:ℕ) := by push_cast; rw [←ha]; ring
  rw [Rat.cast_zpow,Rat.cast_pow,Rat.cast_natCast,cast,← zpow_natCast,← zpow_mul,
    mul_comm _ q.num,zpow_mul,zpow_natCast,← clear_rpow (abs_nonneg x) q,e,pow_mul]

end ThreeFours.Decimal
