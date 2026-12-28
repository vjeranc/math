import Math.ThreeFours.Radicals
import Math.Shared.Trees.Carry

/-!
# Uniqueness of a positive split of a power

For any integer n ≥ 3 and positive reals x, y, if x can be written
with one four, then x n^a + y n^b = 1 has at most one solution in
integers (a,b). Two solutions force x to be rational and to have
a multiple by a power of n strictly between 1 - 1/n and 1.
-/
namespace ThreeFours.QDomain
set_option autoImplicit false
variable {n M r D K : ℕ} {a b c d : ℤ} {x y : ℝ}

private theorem cancel_power (hn : 1 < n) (cop : D.Coprime n)
    (e : (r:ℝ) * n^a * D = K) : D ∣ K := by
  cases a with
  | ofNat i =>
    refine ⟨r * n^i,?_⟩
    rw [mul_comm]
    change (r:ℝ) * n^(i:ℤ) * D = K at e
    rw [zpow_natCast] at e
    exact_mod_cast e.symm
  | negSucc i =>
    apply (cop.pow_right (i+1)).dvd_of_dvd_mul_right
    refine ⟨r,?_⟩
    rw [zpow_negSucc,mul_comm _ (D:ℝ),← mul_assoc,← div_eq_mul_inv] at e
    have pos : (0:ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
    exact_mod_cast ((div_eq_iff (by positivity)).mp e).symm

/-- At two distinct alignments the exponents move in opposite directions.
Eliminating the second operand determines the first up to a power of n. -/
theorem ordered_splits {z : ℝ} (hn : 1 < n) (hx : 0 < x) (hy : 0 < y)
    (e : x * (n:ℝ)^a + y * (n:ℝ)^b = z)
    (f : x * (n:ℝ)^c + y * (n:ℝ)^d = z) (lt : a < c) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ c = a+i ∧ b = d+j ∧
      x * (n:ℝ)^a * ((n:ℝ)^(i+j) - 1) = z * ((n:ℝ)^j - 1) := by
  have large : (1:ℝ) < n := by exact_mod_cast hn
  have nz : (n:ℝ) ≠ 0 := (zero_lt_one.trans large).ne'
  have db : d < b := by
    have u := mul_lt_mul_of_pos_left (zpow_lt_zpow_right₀ large lt) hx
    apply (zpow_lt_zpow_iff_right₀ large).mp
    apply lt_of_mul_lt_mul_left _ hy.le
    linarith
  obtain ⟨i,hi,ci⟩ : ∃ i : ℕ, 0 < i ∧ c = a+i := ⟨(c-a).toNat,by omega,by omega⟩
  obtain ⟨j,hj,bj⟩ : ∃ j : ℕ, 0 < j ∧ b = d+j := ⟨(b-d).toNat,by omega,by omega⟩
  refine ⟨i,j,hi,hj,ci,bj,?_⟩
  rw [bj,zpow_add₀ nz,zpow_natCast] at e
  rw [ci,zpow_add₀ nz,zpow_natCast] at f
  rw [pow_add]
  linear_combination (n:ℝ)^j * f - e

/-- Powers of n can be cancelled in a divisibility test modulo n^i - 1. -/
theorem gap_dvd_of_scaled {i : ℕ} (hn : 1 < n) (hi : 0 < i)
    (e : (r:ℝ) * n^a * ((n:ℝ)^i - 1) = K) : n^i-1 ∣ K := by
  have cop : (n^i-1).Coprime n := by
    apply Nat.Coprime.of_dvd_right (dvd_pow_self n hi.ne')
    rw [Nat.coprime_self_sub_left (Nat.one_le_pow _ _ (by omega))]
    exact Nat.coprime_one_left _
  apply cancel_power (r:=r) (a:=a) hn cop
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),Nat.cast_one,Nat.cast_pow,e]

theorem gap_ratio_exclusion {k j : ℕ} (hn : 1 < n) (hj : 0 < j) (lt : j < k)
    (hm : 0 < M) (small : M ≤ n)
    (e : (r:ℝ) * n^a * ((n:ℝ)^k - 1) = M * ((n:ℝ)^j - 1)) : False := by
  have low : 1 < n^j := one_lt_pow₀ hn hj.ne'
  have high : n*n^j ≤ n^k := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) lt
  have big : M * (n^j-1) < n^k-1 := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ small)
    have : n ≤ n*n^j := Nat.le_mul_of_pos_right n (by omega)
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  apply big.not_ge
  apply Nat.le_of_dvd (Nat.mul_pos hm (by omega))
  apply gap_dvd_of_scaled (r:=r) (a:=a) hn (hj.trans lt)
  rw [Nat.cast_mul,Nat.cast_sub low.le,Nat.cast_one,Nat.cast_pow,e]

private theorem no_second (hn : 1 < n) (hm : 0 < M) (small : M ≤ n)
    (hx : 0 < x) (hy : 0 < y) (den : (M:ℝ) * x = r)
    (e : x * (n:ℝ)^a + y * (n:ℝ)^b = 1)
    (f : x * (n:ℝ)^c + y * (n:ℝ)^d = 1) (lt : a < c) : False := by
  obtain ⟨i,j,hi,hj,_,_,sub⟩ := ordered_splits hn hx hy e f lt
  apply gap_ratio_exclusion (r:=r) (a:=a) hn hj (show j < i+j by omega) hm small
  rw [← den,mul_assoc,mul_assoc,← mul_assoc x,sub,one_mul]

/-- It suffices to rule out two splits ordered by their first exponent. -/
theorem unique_of_ordered {z : ℝ} (hn : 1 < n) (hy : 0 < y)
    (ordered : ∀ {a b c d : ℤ}, x * (n:ℝ)^a + y * (n:ℝ)^b = z →
      x * (n:ℝ)^c + y * (n:ℝ)^d = z → a < c → False) :
    (FourCost.choices n x y z).Subsingleton := by
  rintro ⟨a,b⟩ e ⟨c,d⟩ f
  change x * (n:ℝ)^a + y * (n:ℝ)^b = z at e
  change x * (n:ℝ)^c + y * (n:ℝ)^d = z at f
  rcases lt_trichotomy a c with h|rfl|h
  · exact (ordered e f h).elim
  · have inj : Function.Injective (fun i : ℤ => (n:ℝ)^i) :=
      (show StrictMono (fun i : ℤ => (n:ℝ)^i) from fun _ _ h =>
        zpow_lt_zpow_right₀ (by exact_mod_cast hn) h).injective
    exact Prod.ext rfl (inj (mul_left_cancel₀ hy.ne' (add_left_cancel (e.trans f.symm))))
  exact (ordered f e h).elim

/-- A positive operand of denominator at most n allows at most one alignment. -/
theorem small_denominator_unique_alignment (hn : 1 < n) (hm : 0 < M) (small : M ≤ n)
    (hx : 0 < x) (hy : 0 < y) (den : (M:ℝ) * x = r) :
    (FourCost.choices n x y 1).Subsingleton :=
  unique_of_ordered hn hy (no_second hn hm small hx hy den)

/-- For denominator n+1 the exponent pairs (0,1) and (1,0) both work. -/
theorem denominator_sharp (hn : 1 < n) :
    let x := 1 / ((n:ℝ)+1)
    x * (n:ℝ)^(0:ℤ) + x * (n:ℝ)^(1:ℤ) = 1 ∧
    x * (n:ℝ)^(1:ℤ) + x * (n:ℝ)^(0:ℤ) = 1 := by
  dsimp only
  rw [zpow_zero,zpow_one,add_comm _ (_ * 1),and_self]
  field_simp
  ring

/-- The three nonintegral rational one-four values cannot enter this band. -/
theorem fractional_band (hn : 3 ≤ n) (frac : (2:ℝ)/5 ≤ x ∧ x ≤ 2/3)
    (lo : (n:ℝ)-1 < n * (x * (n:ℝ)^c)) (up : x * (n:ℝ)^c ≤ 1) : False := by
  have large : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (1:ℝ) < n := by linarith
  have hx : 0 < x := by linarith [frac.1]
  rcases le_or_gt c 0 with h|h
  · have u := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ pos.le h) hx.le
    rw [zpow_zero,mul_one] at u
    nlinarith [mul_le_mul_of_nonneg_left (u.trans frac.2) (zero_lt_one.trans pos).le]
  have u := mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ pos.le (show 1 ≤ c by omega)) hx.le
  rw [zpow_one] at u
  nlinarith [mul_le_mul frac.1 large (by norm_num) hx.le]

private theorem one_four_split (hn : 3 ≤ n) (w : Writes 1 x)
    (hx : 0 < x) (hy : 0 < y)
    (e : x * (n:ℝ)^a + y * (n:ℝ)^b = 1)
    (f : x * (n:ℝ)^c + y * (n:ℝ)^d = 1) (lt : a < c) : False := by
  obtain ⟨i,j,hi,hj,_,bj,sub⟩ := ordered_splits (by omega) hx hy e f lt
  rw [one_mul] at sub
  have large : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (1:ℝ) < n := by linarith
  have rat : ∃ q : ℚ, (q:ℝ) = x := by
    refine ⟨((n:ℚ)^j - 1) / ((n:ℚ)^a * ((n:ℚ)^(i+j) - 1)),?_⟩
    have nz := sub_pos.mpr (one_lt_pow₀ pos (show i+j ≠ 0 by omega))
    push_cast
    rw [div_eq_iff (by positivity),← mul_assoc,sub]
  obtain ⟨q,rfl⟩ := rat
  have mag := magnitude (x:=q) w
  rw [abs_of_pos (by exact_mod_cast hx : 0 < q)] at mag
  have frac : (2:ℝ)/5 ≤ q ∧ (q:ℝ) ≤ 2/3 := by
    rcases mag with ⟨m,_,rfl⟩|rfl|rfl|rfl
    · exact (no_second (by omega) (by decide : 0 < 1) (by omega) hx hy
        (r:=m) (by simp) e f lt).elim
    all_goals norm_num
  have nz : (n:ℝ) ≠ 0 := (zero_lt_one.trans pos).ne'
  have h := mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ pos.le (show d+1 ≤ b by omega)) hy.le
  rw [zpow_add₀ nz,zpow_one] at h
  apply fractional_band (c:=c) hn frac
  · have u := mul_pos hx (zpow_pos (zero_lt_one.trans pos) a)
    nlinarith only [h,e,u,congrArg (fun t : ℝ => n*t) f]
  linarith [mul_pos hy (zpow_pos (zero_lt_one.trans pos) d)]

/-- At most one alignment for a positive sum with a one-four operand.
Neither operand is assumed rational. -/
theorem one_four_unique_alignment (hn : 3 ≤ n) (w : Writes 1 x)
    (hx : 0 < x) (hy : 0 < y) : (FourCost.choices n x y 1).Subsingleton :=
  unique_of_ordered (by omega) hy (one_four_split hn w hx hy)

/-- Allow the target itself to move along the powers of n.
Every solution is a common shift of any other solution. -/
theorem relative_exponents {k l : ℤ} (hn : 3 ≤ n) (w : Writes 1 x)
    (hx : 0 < x) (hy : 0 < y)
    (e : x * (n:ℝ)^a + y * (n:ℝ)^b = (n:ℝ)^k)
    (f : x * (n:ℝ)^c + y * (n:ℝ)^d = (n:ℝ)^l) :
    (a-k,b-k) = (c-l,d-l) := by
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  apply one_four_unique_alignment hn w hx hy
  · exact (FourCost.normalize nz).mp (by rwa [one_mul])
  exact (FourCost.normalize nz).mp (by rwa [one_mul])

/-- At base two the one-four number √(4/9) already allows two alignments. -/
theorem one_four_sharp :
    Writes 1 ((2:ℝ)/3) ∧ ¬ (FourCost.choices 2 (2/3) (2/3) 1).Subsingleton := by
  constructor
  · have h : Writes 1 ((4:ℝ)/9) := .lit (.inl ⟨rfl,.inr (.inr rfl)⟩)
    have u := h.sqrt (by norm_num)
    rwa [show Real.sqrt (4/9) = 2/3 by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num] at u
  · intro sub
    have e : ((-1,0) : ℤ × ℤ) = (0,-1) :=
      sub (by norm_num [FourCost.choices]) (by norm_num [FourCost.choices])
    exact (by decide : ((-1,0) : ℤ × ℤ) ≠ (0,-1)) e

#print axioms relative_exponents
#print axioms one_four_sharp
end ThreeFours.QDomain
