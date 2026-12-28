import Math.ThreeFours.PositiveSplits

/-!
# Subtraction as a positive split

Moving a term changes the target. For a base n ≥ 3 and a one-four
operand on either side of the minus sign, two alignments occur exactly
for consecutive geometric sums, up to independent powers of n.
-/

namespace FourCost
set_option autoImplicit false
variable {n x y : ℝ} {a b k : ℤ}

def differences (n x y : ℝ) : Set (ℤ × ℤ) :=
  {p | x * n^p.1 - y * n^p.2 = 1}

/-- Normalize by the exponent of the minuend. The inverse uses the same formula. -/
def moveTerm : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (-p.1,p.2-p.1)
  invFun p := (-p.1,p.2-p.1)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

theorem move_iff (hn : n ≠ 0) :
    x * n^a - y * n^b = n^k ↔ (k-a,b-a) ∈ choices n 1 y x := by
  change _ ↔ 1 * n^(k-a) + y * n^(b-a) = x
  rw [← normalize hn,one_mul,sub_eq_iff_eq_add,eq_comm]

theorem moved (hn : n ≠ 0) :
    moveTerm '' differences n x y = choices n 1 y x := by
  apply Set.ext
  intro p
  obtain ⟨⟨a,b⟩,rfl⟩ := moveTerm.surjective p
  simp only [Set.mem_image,moveTerm.injective.eq_iff,exists_eq_right]
  change x * n^a - y * n^b = 1 ↔ (-a,b-a) ∈ choices n 1 y x
  simpa only [zpow_zero,zero_sub] using
    (move_iff (a:=a) (b:=b) (k:=0) (x:=x) (y:=y) hn)

theorem two_differences (hn : 2 ≤ n) (hy : 0 < y) (x : ℝ) :
    (differences n x y).Finite ∧ (differences n x y).ncard ≤ 2 := by
  have t := two_alignments hn one_pos hy x
  rw [← moved (by linarith : n ≠ 0),Set.ncard_image_of_injective _ moveTerm.injective] at t
  exact ⟨t.1.of_finite_image moveTerm.injective.injOn,t.2⟩

end FourCost

namespace ThreeFours.QDomain
open FourCost
set_option autoImplicit false

variable {n i j : ℕ} {a b c d t : ℤ} {x y : ℝ}

/-- Ratio of two differences of powers. -/
noncomputable def gapRatio (n i j : ℕ) : ℝ :=
  ((n:ℝ)^i - 1) / ((n:ℝ)^j - 1)

private theorem ordered_difference (hn : 1 < n) (hy : 0 < y)
    (e : (a,b) ∈ choices n 1 y x) (f : (c,d) ∈ choices n 1 y x) (lt : a < c) :
    ∃ (i j : ℕ) (r s : ℤ), 0 < i ∧ 0 < j ∧
      x = (n:ℝ)^r * gapRatio n (i+j) j ∧ y = (n:ℝ)^s * gapRatio n i j := by
  change 1 * (n:ℝ)^a + y * (n:ℝ)^b = x at e
  change 1 * (n:ℝ)^c + y * (n:ℝ)^d = x at f
  obtain ⟨i,j,hi,hj,ci,bj,g⟩ := ordered_splits hn one_pos hy e f lt
  have pos : (1:ℝ) < n := by exact_mod_cast hn
  have nz := (zero_lt_one.trans pos).ne'
  have den := (sub_pos.mpr (one_lt_pow₀ pos hj.ne')).ne'
  refine ⟨i,j,a,a-d,hi,hj,?_,?_⟩
  · rw [gapRatio,← mul_div_assoc,eq_div_iff den,← g,one_mul]
  rw [gapRatio,zpow_sub₀ nz,div_mul_div_comm,eq_div_iff (mul_ne_zero (zpow_ne_zero _ nz) den)]
  rw [ci,zpow_add₀ nz,zpow_natCast] at f
  rw [bj,zpow_add₀ nz,zpow_natCast] at e
  linarith

/-- Two alignments force both operands to be rational, with related exponents. -/
private theorem difference_shape (hn : 1 < n) (hy : 0 < y)
    (h : ¬ (choices n 1 y x).Subsingleton) :
    ∃ (i j : ℕ) (r s : ℤ), 0 < i ∧ 0 < j ∧
      x = (n:ℝ)^r * gapRatio n (i+j) j ∧ y = (n:ℝ)^s * gapRatio n i j := by
  by_contra impossible
  apply h
  apply unique_of_ordered hn hy
  intro a b c d e f lt
  exact impossible (ordered_difference hn hy (a:=a) (b:=b) (c:=c) (d:=d) e f lt)

private theorem integer_ratio (hn : 1 < n) (hj : 0 < j)
    {r : ℕ} (e : (r:ℝ) = (n:ℝ)^t * gapRatio n i j) : j ∣ i := by
  have large : (1:ℝ) < n := by exact_mod_cast hn
  have den := (sub_pos.mpr (one_lt_pow₀ large hj.ne')).ne'
  have nz := (zero_lt_one.trans large).ne'
  have dvd : n^j-1 ∣ n^i-1 := by
    apply gap_dvd_of_scaled (r:=r) (a:=-t) hn hj
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),Nat.cast_one,Nat.cast_pow,
      e,mul_comm _ ((n:ℝ)^(-t)),← mul_assoc,← zpow_add₀ nz,neg_add_cancel,zpow_zero,
      one_mul,gapRatio,div_mul_cancel₀ _ den]
  rw [Nat.dvd_iff_mod_eq_zero,Nat.pow_sub_one_mod_pow_sub_one] at dvd
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra ne
  have := one_lt_pow₀ hn ne
  omega

private theorem fractional_ratio (hn : 3 ≤ n) (hi : 0 < i) (hj : 0 < j)
    (frac : (2:ℝ)/5 ≤ x ∧ x ≤ 2/3) (e : x = (n:ℝ)^t * gapRatio n i j) :
    j < i := by
  by_contra! h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have pos : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have nz := (zero_lt_one.trans pos).ne'
  have den := sub_pos.mpr (one_lt_pow₀ pos hj.ne')
  have eq : x * (n:ℝ)^((k:ℤ)-t) = ((n:ℝ)^(i+k) - n^k) / ((n:ℝ)^(i+k) - 1) := by
    rw [e,mul_comm _ ((n:ℝ)^(_-t:ℤ)),← mul_assoc,← zpow_add₀ nz,sub_add_cancel,
      zpow_natCast,gapRatio,← mul_div_assoc,mul_sub,mul_one,← pow_add,add_comm k i]
  apply fractional_band (c:=(k:ℤ)-t) hn frac
  · rw [eq,← mul_div_assoc,lt_div_iff₀ den]
    have g : (n:ℝ)*n^k ≤ n^(i+k) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ pos.le (by omega)
    nlinarith
  rw [eq,div_le_one den]
  exact sub_le_sub_left (one_le_pow₀ pos.le) _


/-- A one-four input forces the shorter spacing to divide the longer.
The fractional case 4/9 at n = 3 is an integer after multiplying by 3². -/
theorem one_four_ratio (hn : 3 ≤ n) (hi : 0 < i) (hj : 0 < j)
    (w : Writes 1 x) (e : x = (n:ℝ)^t * gapRatio n i j) : j ∣ i := by
  have large : 1 < n := by omega
  have pos : (1:ℝ) < n := by exact_mod_cast large
  have nz := (zero_lt_one.trans pos).ne'
  have den := (sub_pos.mpr (one_lt_pow₀ pos hj.ne')).ne'
  have hx : 0 < x := by
    rw [e,gapRatio]
    exact mul_pos (zpow_pos (zero_lt_one.trans pos) _)
      (div_pos (sub_pos.mpr (one_lt_pow₀ pos hi.ne')) (sub_pos.mpr (one_lt_pow₀ pos hj.ne')))
  have rat : ∃ q : ℚ, (q:ℝ) = x :=
    ⟨(n:ℚ)^t * (((n:ℚ)^i - 1) / ((n:ℚ)^j - 1)),by rw [e,gapRatio]; push_cast; rfl⟩
  have small {M r : ℕ} (hm : 0 < r) (hr : r ≤ n)
      (f : (M:ℝ) * x = r) (frac : (2:ℝ)/5 ≤ x ∧ x ≤ 2/3) : False := by
    have lt := fractional_ratio hn hi hj frac e
    apply gap_ratio_exclusion (r:=M) (a:=t) large hj lt hm hr
    rw [← f,e,gapRatio,mul_assoc,mul_assoc,mul_assoc,div_mul_cancel₀ _ den]
  obtain ⟨q,rfl⟩ := rat
  have mag := magnitude (x:=q) w
  rw [abs_of_pos (by exact_mod_cast hx : 0 < q)] at mag
  rcases mag with ⟨m,_,rfl⟩|rfl|rfl|rfl
  · rw [Rat.cast_natCast] at e
    exact integer_ratio large hj e
  · exact (small (M:=5) (r:=2) (by decide) (by omega) (by norm_num) (by norm_num)).elim
  · by_cases h : n = 3
    · apply integer_ratio (t:=2+t) (r:=4) large hj
      rw [zpow_add₀ nz,mul_assoc,← e,h]
      norm_num
    exact (small (M:=9) (r:=4) (by decide) (by omega) (by norm_num) (by norm_num)).elim
  exact (small (M:=3) (r:=2) (by decide) (by omega) (by norm_num) (by norm_num)).elim


/-- The h-term geometric sum with ratio n^j. -/
noncomputable def geometricSum (n j h : ℕ) : ℝ :=
  ∑ l ∈ Finset.range h, ((n:ℝ)^j)^l

private theorem ratio_eq_sum (hn : 1 < n) (hj : 0 < j) (h : ℕ) :
    gapRatio n (j*h) j = geometricSum n j h := by
  have large : (1:ℝ) < n := by exact_mod_cast hn
  rw [geometricSum,geom_sum_eq (one_lt_pow₀ large hj.ne').ne',gapRatio,pow_mul]

private theorem consecutive_sums {h : ℕ} {r s : ℤ}
    (hn : 1 < n) (hj : 0 < j) (hh : 0 < h)
    (ex : x = (n:ℝ)^r * geometricSum n j (h+1))
    (ey : y = (n:ℝ)^s * geometricSum n j h) :
    ¬ (choices n 1 y x).Subsingleton := by
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hn).ne'
  have first : (r,r-s+j) ∈ choices n 1 y x := by
    change 1 * (n:ℝ)^r + y * (n:ℝ)^(r-s+j) = x
    rw [ex,ey,zpow_add₀ nz,zpow_sub₀ nz,zpow_natCast,geometricSum,geometricSum,geom_sum_succ]
    field_simp
    ring
  have last : (r+↑(j*h),r-s) ∈ choices n 1 y x := by
    change 1 * (n:ℝ)^(r+↑(j*h)) + y * (n:ℝ)^(r-s) = x
    rw [ex,ey,zpow_add₀ nz,zpow_sub₀ nz,zpow_natCast,pow_mul,geometricSum,geometricSum,
      geom_sum_succ']
    field_simp
  intro u
  have eq := congrArg Prod.fst (u first last)
  change r = r + ↑(j*h) at eq
  have := Nat.mul_pos hj hh
  omega

/-- Exact classification in both operand orders. Moving the subtrahend
gives n^u + y n^v = x. The two solutions correspond to removing either
the first or the last term of a geometric sum. -/
theorem two_differences_iff (hn : 3 ≤ n) (hy : 0 < y)
    (w : Writes 1 x ∨ Writes 1 y) :
    (differences n x y).ncard = 2 ↔
      ∃ (j h : ℕ) (r s : ℤ), 0 < j ∧ 0 < h ∧
        x = (n:ℝ)^r * geometricSum n j (h+1) ∧ y = (n:ℝ)^s * geometricSum n j h := by
  have large : 1 < n := by omega
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans large).ne'
  obtain ⟨fin,bound⟩ := two_differences (by exact_mod_cast (show 2 ≤ n by omega) : (2:ℝ) ≤ n) hy x
  let : Finite (differences n x y) := fin
  have two : (differences n x y).ncard = 2 ↔ ¬ (differences n x y).Subsingleton := by
    rw [← Set.ncard_le_one_iff_subsingleton]
    omega
  rw [two,← moveTerm.injective.subsingleton_image_iff,moved nz]
  constructor
  · intro non
    obtain ⟨i,j,r,s,hi,hj,ex,ey⟩ := difference_shape large hy non
    have div : j ∣ i := by
      rcases w with wx|wy
      · exact (Nat.dvd_add_iff_left (dvd_refl j)).mpr
          (one_four_ratio hn (by omega) hj wx ex)
      exact one_four_ratio hn hi hj wy ey
    obtain ⟨h,rfl⟩ := div
    rw [← Nat.mul_succ,ratio_eq_sum large hj] at ex
    rw [ratio_eq_sum large hj] at ey
    exact ⟨j,h,r,s,hj,Nat.pos_of_mul_pos_left hi,ex,ey⟩
  rintro ⟨j,h,r,s,hj,hh,ex,ey⟩
  exact consecutive_sums large hj hh ex ey

#print axioms FourCost.two_differences
#print axioms two_differences_iff
end ThreeFours.QDomain
