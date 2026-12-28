import Proofs.Expressions.Real.MinimumFor91.SharedSize

/-! Factorial spacing excludes the shared radical branch for an outer digit
with positive 199-adic valuation. -/
namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local notation "D" => numDerangements
variable {n m k a i j d b : ℕ} {X Y R Z q : ℚ}

theorem segment (j k : ℕ) : j^k*j.factorial ≤ (j+k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem factorial_gap (h : 0 < d) (hd : 100*d ≤ n) (l : 2*m ≤ n) :
    (2*n)^(9*d)*m.factorial < n.factorial := by
  let a := n/2
  have lg : 50 ≤ a := by dsimp [a]; omega
  have hi : n ≤ 2*a+1 := by dsimp [a]; omega
  have big : 2*n < a^2 := by nlinarith
  have u := Nat.pow_lt_pow_left big (by omega : 9*d ≠ 0)
  rw [← pow_mul] at u
  refine (Nat.mul_lt_mul_of_pos_right u (Nat.factorial_pos m)).trans_le ?_
  apply le_trans (Nat.mul_le_mul_left _ (Nat.factorial_le (show m ≤ a by dsimp [a]; omega)))
  exact (segment _ _).trans (Nat.factorial_le (by dsimp [a]; omega))

theorem shared_near (x : Top n) (y : m=0 ∨ Top m) (l : m<n)
    (s : SumData (D n) (D m) q R d) (h : 100*d ≤ n) :
    (n.factorial:ℚ) ≤ 3 * R * 2^d ∧ R ≤ (n.factorial:ℚ) * 2^d := by
  have hn := x.big
  have gap : 2*m ≤ n := by
    rcases y with rfl|u
    · omega
    have := digit_gap x.write u.write hn l
    omega
  have p := s.pos
  have g : (D m:ℚ)*2^d < D n := by
    have mg : D m ≤ m.factorial := by
      by_cases lg : 3 ≤ m
      · have := der_bounds lg; omega
      interval_cases m <;> decide
    have z : 3*2^d ≤ (2*n)^(9*d) := by
      have u := Nat.pow_le_pow_right (by omega : 0 < 2*n) (show 1+d ≤ 9*d by omega)
      rw [pow_add,pow_one] at u
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega : 2 ≤ 2*n) _)).trans u
    have bound := (Nat.mul_le_mul z mg).trans_lt (factorial_gap p h gap)
    have a1 := der_bounds (show 3 ≤ n by omega)
    rw [mul_assoc,mul_comm (2^d)] at bound
    exact_mod_cast (show D m * 2^d < D n by omega)
  have nx : 0 < (D n:ℚ) := by exact_mod_cast der_gt (m:=1) (by omega : 1<n) (by omega)
  have near := sum_near (Entry.der x.write (by omega)) s (.inr g)
  have lo : (n.factorial:ℚ) ≤ 3*D n := by exact_mod_cast (der_bounds (show 3 ≤ n by omega)).1
  have up : (D n:ℚ) ≤ n.factorial := by exact_mod_cast (show D n ≤ n.factorial by
    have := der_bounds (show 3 ≤ n by omega); omega)
  have abs := (abs_le.mp (s.ratio_le nx)).2
  have le : 1+q ≤ 2 := by linarith
  have nn : 0 ≤ 1+q := by linarith [(abs_le.mp (s.ratio_le nx)).1]
  refine ⟨by linarith,?_⟩
  rw [← s.total]
  exact mul_le_mul up (pow_le_pow_left₀ nn le d) (by positivity) (by positivity)

theorem shared_compare (x : Top n) (z : Digit Z) (hz : 0 < p Z) (d0 : 0 < d)
    (h : 100*d ≤ n) (size : 91^(2^k*d) ≤ (2*n)^(7*d)) (hr : 0 < R)
    (bounds : (n.factorial:ℚ) ≤ 3 * R * 2^d ∧ R ≤ (n.factorial:ℚ) * 2^d)
    (e : Relation ((91:ℚ)^(2^k*d)) R Z) (e0 : Linked R Z) : False := by
  obtain ⟨r,rfl,_,big⟩ := Unary.even_int z hz
  have wr : Writes 1 r := by simpa [Atom] using z.2
  obtain ⟨m,wm,u⟩ := wr.origin big
  obtain ⟨l,mr,_⟩ := u.bounds (u.input big)
  let t : ℚ := 91^(2^k*d)
  have nt : 1 < t := one_lt_pow₀ (by norm_num) (by positivity)
  have z1 : (m.factorial:ℚ) ≤ 3*r := by exact_mod_cast l
  have z2 : (r:ℚ) ≤ m.factorial := by exact_mod_cast mr
  have no : t ≠ R*r := by
    intro g
    have s := congrArg p g
    have f := e0.p_eq hr z.1
    unfold p at s f hz
    unfold t at s
    let : Fact (Nat.Prime 199) := ⟨by decide⟩
    rw [padicValRat.pow,show padicValRat 199 (91:ℚ)=0 by decide +kernel,mul_zero,
      padicValRat.mul hr.ne' z.1.ne'] at s
    omega
  have either : R = t * r ∨ (r:ℚ) = t * R := e.resolve_left no
  have paired : R ≤ t*r ∧ (r:ℚ) ≤ t*R := by
    rcases either with f|f
    · exact ⟨f.le,((le_mul_of_one_le_left z.1.le nt.le).trans_eq f.symm).trans
        (le_mul_of_one_le_left hr.le nt.le)⟩
    exact ⟨((le_mul_of_one_le_left hr.le nt.le).trans_eq f.symm).trans
        (le_mul_of_one_le_left z.1.le nt.le),f.le⟩
  have upper : 3*2^d*t ≤ ((2*n:ℕ):ℚ)^(9*d) := by
    have w : 3*2^d*91^(2^k*d) ≤ (2*n)^(9*d) := by
      have u := Nat.pow_le_pow_right (by omega : 0 < 2*n) (show 1+d+7*d ≤ 9*d by omega)
      rw [pow_add,pow_add,pow_one] at u
      exact (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega : 2 ≤ 2*n) _))
        size).trans u
    unfold t
    exact_mod_cast w
  have hn := x.big
  obtain rfl : m=n := by
    rcases lt_trichotomy m n with g|g|g
    · have diff := digit_gap x.write wm hn g
      have b : ((2*n:ℕ):ℚ)^(9*d)*m.factorial < n.factorial := by
        exact_mod_cast factorial_gap d0 h (show 2*m ≤ n by omega)
      have f := (mul_le_mul_of_nonneg_left z2 (by linarith : 0 ≤ t))
      have c := mul_le_mul_of_nonneg_right (paired.1.trans f) (by positivity : 0 ≤ (2:ℚ)^d)
      have q := mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg (α:=ℚ) m.factorial)
      linarith [bounds.1]
    · exact g
    have diff := digit_gap wm x.write (by omega) g
    have b : ((2*m:ℕ):ℚ)^(9*d)*n.factorial < m.factorial := by
      exact_mod_cast factorial_gap d0 (show 100*d ≤ m by omega) (show 2*n ≤ m by omega)
    have f := mul_le_mul_of_nonneg_left bounds.2 (by linarith : 0 ≤ t)
    have c := paired.2.trans f
    have q := mul_le_mul_of_nonneg_right (upper.trans
      (pow_le_pow_left₀ (by positivity) (show ((2*n:ℕ):ℚ) ≤ ((2*m:ℕ):ℚ) by exact_mod_cast (show 2*n ≤ 2*m by omega)) _))
      (Nat.cast_nonneg (α:=ℚ) n.factorial)
    linarith
  have lower : 3*2^d < t := by
    have a := pow_lt_pow_left₀ (by norm_num : (6:ℚ)<91) (by norm_num) d0.ne'
    rw [show (6:ℚ)=3*2 by norm_num,mul_pow] at a
    have b := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3) (show 1 ≤ d from d0)
    rw [pow_one] at b
    exact ((mul_le_mul_of_nonneg_right b (by positivity)).trans_lt a).trans_le
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (by positivity)))
  rcases either with f|f
  · have := mul_lt_mul_of_pos_right lower z.1
    have := mul_le_mul_of_nonneg_right z1 (by positivity : 0 ≤ (2:ℚ)^d)
    linarith [bounds.2]
  have := mul_lt_mul_of_pos_right lower hr
  linarith [bounds.1]

theorem no_shared_radical_of_positive_valuation (g : HighCommon) : False := by
  obtain ⟨k,d,X,Y,q,R,Z,x,y,z,hz,s,e⟩ := g
  have f := shared_link x y z hz s e
  obtain ⟨px,py⟩ := shared_low x y z hz s f
  obtain ⟨j,rfl⟩ := s.dyadic
  have h := shared_close s x z hz px f
  have c := chord s x y (shared_equal x y z hz s f)
  obtain ⟨n,m,rfl,rfl,l,xn,ym⟩ := c.predecessors h px py
  obtain ⟨size,up⟩ := shared_exp xn ym l c h px py z hz e
  exact shared_compare xn z hz s.pos size up c.pos (shared_near xn ym l s size) e f

alias no_shared := no_shared_radical_of_positive_valuation

end ThreeFours.NinetyOne.Geo

namespace ThreeFours.NinetyOne
theorem rational_only (w : Writes 3 (91:ℝ)) : HighProduct := (high w).resolve_right Geo.no_shared_radical_of_positive_valuation
end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.rational_only
