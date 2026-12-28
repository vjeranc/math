import Math.ThreeFours.TargetScale

/-!
# When do two sums agree up to a power of the target?

Fix two positive rationals x, y in different orbits under multiplication by n.
As the relative exponent a varies, the sums x n^a + y have at most one
repeated orbit. A prime divisor of n and a weight taking n to 1 give
an explicit candidate for the two exceptional exponents.
-/

namespace ThreeFours.QDomain.TargetScale
set_option autoImplicit false

variable {n p : ℕ} [Fact p.Prime] {a b d i j : ℤ} {x y : ℚ}

private theorem unit_gap (hn : 1 < n) (hp : p ∣ n) (hi : 0 < i) :
    padicValRat p ((n:ℚ)^i - 1) = 0 := by
  lift i to ℕ using hi.le
  have pos : 1 ≤ n^i := Nat.one_le_pow _ _ (by omega)
  have dn := hp.trans (dvd_pow_self n (show i ≠ 0 by omega))
  have h : ¬ p ∣ n^i - 1 := by
    intro hd
    exact (Fact.out : p.Prime).not_dvd_one
      ((Nat.dvd_sub_iff_right pos dn).mp hd)
  rw [zpow_natCast,← Nat.cast_pow,← Nat.cast_one (R:=ℚ),← Nat.cast_sub pos,
    padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd h,Int.natCast_zero]

private theorem gap_val (hn : 1 < n) (hp : p ∣ n) (h : j < i) :
    padicValRat p ((n:ℚ)^i - (n:ℚ)^j) = j * padicValRat p n := by
  have pos : (1:ℚ) < n := by exact_mod_cast hn
  have nz : (n:ℚ) ≠ 0 := by linarith
  have e : (n:ℚ)^i - (n:ℚ)^j = (n:ℚ)^j * ((n:ℚ)^(i-j) - 1) := by
    rw [mul_sub,mul_one,← zpow_add₀ nz,add_sub_cancel]
  have lt := one_lt_zpow₀ pos (sub_pos.mpr h)
  rw [e,padicValRat.mul (zpow_ne_zero _ nz) (sub_ne_zero.mpr lt.ne'),
    unit_gap hn hp (sub_pos.mpr h),padicValRat.zpow,add_zero]

private theorem val_ne (hn : 1 < n) (hp : p ∣ n) : padicValRat p n ≠ 0 := by
  rw [padicValRat.of_nat]
  exact_mod_cast (dvd_iff_padicValNat_ne_zero (show n ≠ 0 by omega)).mp hp

variable (s : TargetScale n)

/-- If x < y and x(n^i - 1) = y(n^j - 1), the smaller exponent j is
visible in the valuation of y - x. Then i follows by taking the weight. -/
def readPair (p : ℕ) (x y : ℚ) : ℤ × ℤ :=
  let j := (padicValRat p (y-x) - padicValRat p x) / padicValRat p n
  (s.w (1 + y * ((n:ℚ)^j - 1) / x), j)

private theorem readPair_spec (hp : p ∣ n) (hx : 0 < x) (lt : x < y)
    (hj : 0 < j) (e : x * ((n:ℚ)^i - 1) = y * ((n:ℚ)^j - 1)) :
    s.readPair p x y = (i,j) := by
  have hn : (1:ℚ) < n := by exact_mod_cast s.large
  have pos := sub_pos.mpr (one_lt_zpow₀ hn hj)
  have ij : j < i := by
    have := mul_lt_mul_of_pos_right lt pos
    rw [← e,mul_lt_mul_iff_right₀ hx,sub_lt_sub_iff_right,zpow_lt_zpow_iff_right₀ hn] at this
    exact this
  have f : (y-x) * ((n:ℚ)^j - 1) = x * ((n:ℚ)^i - (n:ℚ)^j) := by linarith
  have v := congrArg (padicValRat p) f
  rw [padicValRat.mul (sub_pos.mpr lt).ne' pos.ne',unit_gap s.large hp hj,
    add_zero,padicValRat.mul hx.ne' (sub_ne_zero.mpr (zpow_lt_zpow_right₀ hn ij).ne'),
    gap_val s.large hp ij] at v
  unfold readPair
  rw [v,add_sub_cancel_left,Int.mul_ediv_cancel _ (val_ne s.large hp)]
  dsimp only
  rw [← e,mul_div_cancel_left₀ _ hx.ne',add_sub_cancel,s.pow,s.unit,mul_one]

/-- Candidate for the sole ordered pair a < b with the same sum orbit.
The two sums must still be compared, since the candidate can fail. -/
def candidate (p : ℕ) (x y : ℚ) : ℤ × ℤ :=
  let d := (padicValRat p y - padicValRat p x) / padicValRat p n
  let u := x * (n:ℚ)^d
  let ij := if u < y then s.readPair p u y else (s.readPair p y u).swap
  (d - ij.2, d + ij.1)

private theorem balance (hn : 1 < n) (hp : p ∣ n) (hx : 0 < x) (hy : 0 < y)
    (hi : 0 < i) (hj : 0 < j)
    (e : x * (n:ℚ)^d * ((n:ℚ)^i - 1) = y * ((n:ℚ)^j - 1)) :
    (padicValRat p y - padicValRat p x) / padicValRat p n = d := by
  have h : (1:ℚ) < n := by exact_mod_cast hn
  have hu := mul_pos hx (zpow_pos (zero_lt_one.trans h) d)
  have v := congrArg (padicValRat p) e
  rw [padicValRat.mul hu.ne' (sub_pos.mpr (one_lt_zpow₀ h hi)).ne',
    padicValRat.mul hy.ne' (sub_pos.mpr (one_lt_zpow₀ h hj)).ne',
    unit_gap hn hp hi,unit_gap hn hp hj,add_zero,add_zero,
    padicValRat.mul hx.ne' (zpow_pos (zero_lt_one.trans h) d).ne',padicValRat.zpow] at v
  rw [← v,add_sub_cancel_left,Int.mul_ediv_cancel _ (val_ne hn hp)]

private theorem locate (hp : p ∣ n) (hx : 0 < x) (hy : 0 < y)
    (hxy : s.rep x ≠ s.rep y) (hi : 0 < i) (hj : 0 < j)
    (e : x * (n:ℚ)^d * ((n:ℚ)^i - 1) = y * ((n:ℚ)^j - 1)) :
    s.candidate p x y = (d-j,d+i) := by
  have hu := mul_pos hx (zpow_pos s.positive d)
  have ne : x * (n:ℚ)^d ≠ y := by
    intro eq
    exact hxy ((s.shift hx d).symm.trans (congrArg s.rep eq))
  unfold candidate
  rw [balance s.large hp hx hy hi hj e]
  dsimp only
  rcases ne.lt_or_gt with lt|lt
  · rw [ite_eq_left lt,s.readPair_spec hp hu lt hj e]
  rw [ite_eq_right lt.not_gt,s.readPair_spec hp hy lt hi e.symm]
  rfl

def sumRep (x y : ℚ) (a : ℤ) := s.rep (x * (n:ℚ)^a + y)

private theorem split_collision (hx : 0 < x) (hy : 0 < y) (lt : a < b)
    (eq : s.sumRep x y a = s.sumRep x y b) :
    ∃ d i j : ℤ, 0 < i ∧ 0 < j ∧ a = d-j ∧ b = d+i ∧
      x * (n:ℚ)^d * ((n:ℚ)^i - 1) = y * ((n:ℚ)^j - 1) := by
  have hn : (1:ℚ) < n := by exact_mod_cast s.large
  have nz := s.positive.ne'
  have ha := add_pos (mul_pos hx (zpow_pos s.positive a)) hy
  obtain ⟨j,e⟩ := (s.orbit_iff ha).mp eq.symm
  have hj : 0 < j := by
    have h := add_lt_add_left (mul_lt_mul_of_pos_left (zpow_lt_zpow_right₀ hn lt) hx) y
    rw [e,lt_mul_iff_one_lt_right ha] at h
    exact (zpow_lt_zpow_iff_right₀ hn).mp (by rwa [zpow_zero])
  rw [add_mul,mul_assoc,← zpow_add₀ nz] at e
  have g : a+j < b := by
    have f := lt_mul_of_one_lt_right hy (one_lt_zpow₀ hn hj)
    apply (zpow_lt_zpow_iff_right₀ hn).mp
    apply lt_of_mul_lt_mul_left _ hx.le
    linarith
  refine ⟨a+j,b-(a+j),j,by omega,hj,by omega,by omega,?_⟩
  rw [mul_sub,mul_one,mul_assoc,← zpow_add₀ nz,add_sub_cancel]
  linarith

/-- All collisions a < b between the sum orbits of two different input
orbits have the same explicit pair of exponents. Any prime p dividing n works. -/
theorem collision_eq_candidate (hp : p ∣ n) (hx : 0 < x) (hy : 0 < y)
    (hxy : s.rep x ≠ s.rep y) (lt : a < b) (eq : s.sumRep x y a = s.sumRep x y b) :
    (a,b) = s.candidate p x y := by
  obtain ⟨d,i,j,hi,hj,rfl,rfl,e⟩ := s.split_collision hx hy lt eq
  exact (s.locate hp hx hy hxy hi hj e).symm

theorem unique_collision (hx : 0 < x) (hy : 0 < y) (hxy : s.rep x ≠ s.rep y) :
    {ab : ℤ × ℤ | ab.1 < ab.2 ∧ s.sumRep x y ab.1 = s.sumRep x y ab.2}.Subsingleton := by
  let : Fact n.minFac.Prime := ⟨Nat.minFac_prime s.large.ne'⟩
  rintro ⟨a,b⟩ ⟨lt,eq⟩ ⟨c,d⟩ ⟨lt',eq'⟩
  exact (s.collision_eq_candidate n.minFac_dvd hx hy hxy lt eq).trans
    (s.collision_eq_candidate n.minFac_dvd hx hy hxy lt' eq').symm


/-- On the same orbit the only repeated sums come from exchanging the terms. -/
theorem same_orbit_iff (hx : 0 < x) (hy : 0 < y)
    (hxy : s.rep x = s.rep y) (lt : a < b) :
    s.sumRep x y a = s.sumRep x y b ↔ a+b = 2 * (s.w y - s.w x) := by
  let t := s.w y - s.w x
  have yt : y = x * (n:ℚ)^t := (s.equal_iff hx).mp hxy.symm
  have hn : (1:ℚ) < n := by exact_mod_cast s.large
  have nz := s.positive.ne'
  constructor
  · intro eq
    obtain ⟨d,i,j,hi,hj,rfl,rfl,e⟩ := s.split_collision hx hy lt eq
    let : Fact n.minFac.Prime := ⟨Nat.minFac_prime s.large.ne'⟩
    have f := balance s.large n.minFac_dvd hx hy hi hj e
    rw [yt,padicValRat.mul hx.ne' (zpow_ne_zero _ nz),padicValRat.zpow,add_sub_cancel_left,
      Int.mul_ediv_cancel _ (val_ne s.large n.minFac_dvd)] at f
    rw [← f,← yt,mul_right_inj' hy.ne',sub_left_inj] at e
    have inj : Function.Injective (fun i : ℤ => (n:ℚ)^i) :=
      (show StrictMono (fun i : ℤ => (n:ℚ)^i) from fun _ _ h => zpow_lt_zpow_right₀ hn h).injective
    have := inj e
    change d-j+(d+i) = 2*t
    omega
  · intro eq
    have ha := add_pos (mul_pos hx (zpow_pos s.positive a)) hy
    apply Eq.symm
    apply (s.orbit_iff ha).mpr
    refine ⟨b-t,?_⟩
    change a+b = 2*t at eq
    rw [yt,add_mul,mul_assoc,mul_assoc,← zpow_add₀ nz,← zpow_add₀ nz,
      show a+(b-t)=t by omega,show t+(b-t)=b by omega,add_comm]

/-- Every base has an exceptional pair, witnessed by 1 and n+1. -/
theorem sharp :
    s.rep 1 ≠ s.rep ((n:ℚ)+1) ∧ s.sumRep 1 ((n:ℚ)+1) (-1) = s.sumRep 1 ((n:ℚ)+1) 2 := by
  have hn : (1:ℚ) < n := by exact_mod_cast s.large
  have h2 : (2:ℚ) ≤ n := by exact_mod_cast (show 2 ≤ n from s.large)
  constructor
  · intro h
    obtain ⟨k,e⟩ := (s.orbit_iff (by decide : (0:ℚ)<1)).mp h.symm
    rw [one_mul] at e
    have lo : 1 < k := (zpow_lt_zpow_iff_right₀ hn).mp (by rw [zpow_one,← e]; linarith)
    have hi : k < 2 := (zpow_lt_zpow_iff_right₀ hn).mp (by rw [← e]; norm_num; nlinarith)
    omega
  · apply Eq.symm
    apply (s.orbit_iff (show 0 < 1 * (n:ℚ)^(-1:ℤ) + (n+1) by positivity)).mpr
    refine ⟨1,?_⟩
    rw [zpow_one,zpow_neg,zpow_one,zpow_ofNat]
    have nz := s.positive.ne'
    field_simp
    ring

#print axioms unique_collision
#print axioms same_orbit_iff
#print axioms sharp

end ThreeFours.QDomain.TargetScale
