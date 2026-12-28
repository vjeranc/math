import Math.Shared.RealFours
import Math.Shared.Derangements

/-! Binary observations, leading digits, and modular reduction. -/
namespace ThreeFours.Tape
set_option autoImplicit false

/-- A set of observed input positions that certifies a yes answer, with
    the length known. The set may depend on the input. -/
def Observed (n : ℕ) (s : Finset ℕ) :=
  ∀ x : ℕ, 2^n.log2 ≤ x → x < 2^(n.log2+1) →
    (∀ i ∈ s, x.testBit i = n.testBit i) → Writes 1 (x:ℝ)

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

#print axioms der_reduction
end ThreeFours.Tape
