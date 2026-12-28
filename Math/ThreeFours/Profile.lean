import Math.ThreeFours.Growth

/-!
A geometric reading of the four rows with a multiplicative outer operation.
This is a companion to the main proof. It needs no growth estimate for the
inputs and forgets the exponent, the root depth and both quotient directions.
-/
namespace ThreeFours.QDomain.Growth
noncomputable section
local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
variable {T Z B Q : ℚ} {L : ℕ}

/-- An additive measurement of products which vanishes on the target and
the single digit also vanishes on the other operand, in any orientation. -/
theorem annihilate (t : 0 < T) (z : 0 < Z) (b : 0 < B) (e : Table.Scale T Z B)
    (f : ℚ → ℝ) (prod : ∀ {x y : ℚ}, 0 < x → 0 < y → f (x*y) = f x + f y)
    (ht : f T = 0) (hz : f Z = 0) : f B = 0 := by
  rcases e with e|e|e
  · rw [e,prod b z,hz,add_zero] at ht
    exact ht
  · rw [e,prod t z,ht,hz,zero_add]
  · rw [e,prod t b,ht,zero_add] at hz
    exact hz

/-- Subtract the contribution of the target, then normalize at 199. -/
def direction (T X : ℚ) : ℝ := (len X - len T / R T * R X) / P X

/-- The common equation for Q = X, X*Y, X/Y or |X ± Y|. In the last
three cases take B^d = Q, a special case of Table.Power. -/
theorem same_direction (t : Aim L T) (z : 0 < Z) (b : 0 < B)
    (e : Table.Scale T Z B) (power : Table.Power B Q) (pz : P Z ≠ 0) :
    P Q ≠ 0 ∧ direction T Q = direction T Z := by
  have rt : R T ≠ 0 := by linarith [t.size.1, t.size.2]
  let f (x : ℚ) := len x - len T / R T * R x - direction T Z * P x
  have fb : f B = 0 := by
    refine annihilate t.pos z b e f ?_ ?_ ?_
    · intro x y hx hy
      simp only [f,len_mul hx hy,R_mul hx hy,P_mul hx hy]
      ring
    · simp [f,t.unit,div_mul_cancel₀ _ rt]
    · simp [f,direction,div_mul_cancel₀ _ pz]
  obtain ⟨i,_,hi,_,_⟩ := t.bridge z b e
  have pb : P B ≠ 0 := right_ne_zero_of_mul (hi.symm ▸ pz : i * P B ≠ 0)
  obtain ⟨j,m,hm,h⟩ := power
  have p : (m:ℝ) * P B = j * P Q := by
    rw [← P_pow,h]
    unfold P p
    rw [padicValRat.zpow,Int.cast_mul]
  have r : (m:ℝ) * R B = j * R Q := by
    rw [← R_pow,h]
    unfold R r
    rw [padicValRat.zpow,Int.cast_mul]
  have l := congrArg len h
  rw [len_pow,len_zpow] at l
  have nz : (j:ℝ) * P Q ≠ 0 := p ▸ mul_ne_zero (by positivity) pb
  have pq := right_ne_zero_of_mul nz
  refine ⟨pq,(div_eq_iff pq).mpr ?_⟩
  apply mul_left_cancel₀ (left_ne_zero_of_mul nz)
  dsimp only [f] at fb
  linear_combination (m:ℝ) * fb - l + (len T / R T) * r + direction T Z * p

/-- For a single digit the ratio R/P is between 1 and 7 whenever
defined. Centering the interval at 4 also handles P = 0. -/
def StripWidth (c : ℝ) (x : ℚ) : Prop := |R x - 4 * P x| ≤ c * |P x|

variable {X Y : ℚ} {c : ℝ}

theorem one_width (x : Table.Digit X) : StripWidth 3 X := by
  obtain ⟨a,b,c⟩ := level_bounds x.2
  unfold StripWidth
  rw [abs_of_nonneg a,abs_le]
  constructor <;> linarith

theorem product_width (x : Table.Digit X) (y : Table.Digit Y)
    (hx : 0 < X) (hy : 0 < Y) : StripWidth 3 (X*Y) := by
  obtain ⟨a,b,c⟩ := level_bounds x.2
  obtain ⟨u,v,w⟩ := level_bounds y.2
  unfold StripWidth
  rw [R_mul hx hy,P_mul hx hy,abs_of_nonneg (add_nonneg a u),abs_le]
  constructor <;> linarith

theorem quotient_width (x : Table.Digit X) (y : Table.Digit Y)
    (hx : 0 < X) (hy : 0 < Y) (ne : P (X/Y) ≠ 0) : StripWidth 9 (X/Y) := by
  obtain ⟨a,b,c⟩ := level_bounds x.2
  obtain ⟨u,v,w⟩ := level_bounds y.2
  have gap {X Y : ℚ} (x : Table.Digit X) (y : Table.Digit Y) (h : P X < P Y) :
      2 * P X < P Y := by
    unfold P at *
    exact_mod_cast (level x.2).sparse (level y.2) (by exact_mod_cast h)
  unfold StripWidth
  rw [P_div hx hy] at ne ⊢
  rw [R_div hx hy,abs_le]
  rcases lt_or_gt_of_ne (sub_ne_zero.mp ne) with h|h
  · rw [abs_of_neg (sub_neg.mpr h)]
    constructor <;> linarith [gap x y h]
  · rw [abs_of_pos (sub_pos.mpr h)]
    constructor <;> linarith [gap y x h]

theorem StripWidth.normalized (h : StripWidth c X) (p : P X ≠ 0) : |R X / P X - 4| ≤ c := by
  rw [div_sub' p,abs_div,div_le_iff₀ (abs_pos.mpr p)]
  rw [mul_comm (P X) 4]
  exact h

/-- One estimate covers inner powers, products and quotients. The
corresponding upper bounds for the difference of the slopes are 42, 42
and 84. The statement also works for a sum with a suitable width. -/
theorem slope_bound (t : Aim L T) (hz : Table.Digit Z) (z : 0 < Z) (b : 0 < B)
    (e : Table.Scale T Z B) (power : Table.Power B Q) (pz : P Z ≠ 0)
    (h : P Q ≠ 0 → StripWidth c Q) :
    |rho Q - rho Z| ≤ 7 * (c + 3) := by
  obtain ⟨pq,eq⟩ := same_direction t z b e power pz
  have u := abs_le.mp ((h pq).normalized pq)
  have v := abs_le.mp ((one_width hz).normalized pz)
  have w : |R Q / P Q - R Z / P Z| ≤ c + 3 := by
    rw [abs_le]
    constructor <;> linarith
  have r : 0 < R T := by linarith [t.size.1, t.size.2]
  have k : |len T / R T| ≤ 7 := by
    rw [abs_of_nonneg (div_nonneg (by linarith [t.loglo]) r.le),div_le_iff₀ r]
    exact t.loghi
  have s : rho Q - rho Z = len T / R T * (R Q / P Q - R Z / P Z) := by
    simp only [direction,sub_div,mul_div_assoc] at eq
    unfold rho
    rw [mul_sub]
    linarith
  rw [s,abs_mul]
  exact mul_le_mul k w (abs_nonneg _) (by norm_num)

#print axioms same_direction
#print axioms slope_bound
end
end ThreeFours.QDomain.Growth
