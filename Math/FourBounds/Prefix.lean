import Math.FourBounds.Minimum
import Math.FourBounds.Limits
/-! Collisions for exact minima, even after supplying leading bits and residues. -/
namespace ThreeFours.Tape
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem der_reduction (m n : ℕ) (hm : 0 < m) :
    numDerangements n % m = numDerangements (n % (2*m)) % m := by
  have dv : m ∣ 2*m := dvd_mul_left _ _
  rw [← Nat.mod_mod_of_dvd (numDerangements n) dv,
    ← Nat.mod_mod_of_dvd (numDerangements (n % (2*m))) dv]
  have even : Even (2*m) := ⟨m,by omega⟩
  rw [der_period _ _ (by omega) even,der_period _ _ (by omega) even,Nat.mod_mod]

/-- The first k+1 bits, including the leading one. -/
def highBits (k x : ℕ) := x / 2^(x.log2 - k)

theorem same_length {x y k : ℕ} (big : 265 ≤ x) (h : k ≤ x.log2)
    (e : y / 2^(x.log2-k) = x / 2^(x.log2-k)) : y.log2 = x.log2 := by
  let d := 2^(x.log2-k)
  have dp : 0 < d := by unfold d; positivity
  have l : 2^k*d = 2^x.log2 := by unfold d; rw [← pow_add,Nat.add_sub_of_le h]
  have u : 2^(k+1)*d = 2^(x.log2+1) := by
    rw [pow_succ,mul_right_comm,l,pow_succ]
  have lo : 2^k ≤ x / d := (Nat.le_div_iff_mul_le dp).mpr (l ▸ Nat.log2_self_le (by omega))
  have hi : x / d < 2^(k+1) := by
    rw [Nat.div_lt_iff_lt_mul dp,u]
    exact (Nat.log2_lt (by omega)).mp (by omega)
  change y / d = x / d at e
  rw [← e,Nat.le_div_iff_mul_le dp,l] at lo
  rw [← e,Nat.div_lt_iff_lt_mul dp,u] at hi
  rw [Nat.log2_eq_log_two (n:=y)]
  exact Nat.log_eq_of_pow_le_of_lt_pow lo hi

/-- No fixed list of modular features, even with exact bit length and
    a fixed number of high bits, determines the minimum. -/
theorem prefix_collision (m k t : ℕ) (hm : 0 < m) :
    ∃ x y : ℕ, t ≤ x ∧ t ≤ y ∧ k ≤ x.log2 ∧ y.log2 = x.log2 ∧
      highBits k x = highBits k y ∧ x % m = y % m ∧ Batch.Minimum x 1 ∧ Batch.Minimum y 2 := by
  obtain ⟨a,ma,v⟩ := many m
  let u := a.factorial
  have du : m ∣ u := Nat.dvd_factorial hm ma
  have up : 0 < u := Nat.factorial_pos _
  have w : Writes 1 (u:ℝ) := v.fact
  obtain ⟨x,hx,p⟩ := many (265+t+u+2^(k+2*u))
  have b : 265+t+u ≤ x := le_trans (Nat.le_add_right _ _) hx
  have lt : k+2*u ≤ x.log2 := (Nat.le_log2 (by omega)).mpr ((Nat.le_add_left _ _).trans hx)
  let d := 2^(x.log2-k)
  have size : 2*u < d := Nat.lt_two_pow_self.trans_le (pow_le_pow_right₀ (by decide) (by omega))
  have pos : 0 < d := by omega
  have r := Nat.mod_add_div x d
  rw [mul_comm d] at r
  have rm := Nat.mod_lt x pos
  have aux : ∃ y : ℕ, t ≤ y ∧ y ≠ x ∧ y / d = x / d ∧ x % m = y % m ∧ Writes 2 (y:ℝ) := by
    by_cases h : u ≤ x%d
    · refine ⟨x-u,by omega,by omega,Nat.div_eq_of_lt_le (by omega) ?_,?_,?_⟩
      · rw [Nat.succ_mul]; omega
      · conv_lhs => rw [← Nat.sub_add_cancel (show u ≤ x by omega)]
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd du,Nat.add_zero,Nat.mod_mod]
      rw [Nat.cast_sub (by omega : u ≤ x)]
      exact p.sub w
    refine ⟨x+u,by omega,by omega,Nat.div_eq_of_lt_le (by omega) ?_,?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd du,Nat.add_zero,Nat.mod_mod]
    rw [Nat.cast_add]; exact p.add w
  obtain ⟨y,h,dif,e,eq,g⟩ := aux
  have l := same_length (k:=k) (x:=x) (y:=y) (by omega) (by omega) e
  refine ⟨x,y,by omega,h,by omega,l,by unfold highBits; rw [l]; exact e.symm,eq,
    ⟨p,fun _ f => Writes.positive f⟩,g,?_⟩
  intro j f
  change Writes j (y:ℝ) at f
  by_contra! hj
  have : j = 1 := by have := f.positive; omega
  subst j
  have nz : 0 < y := by
    have := (Nat.le_div_iff_mul_le pos).mp (show 1 ≤ y/d by
      rw [e,Nat.le_div_iff_mul_le pos,one_mul]
      exact le_trans (pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)) (Nat.log2_self_le (by omega)))
    omega
  apply isolated p (by omega) _ _ dif f
  · rw [← l]; exact Nat.log2_self_le (by omega)
  rw [← l]; exact (Nat.log2_lt (by omega)).mp (by omega)

#print axioms der_reduction
#print axioms prefix_collision
end ThreeFours.Tape
