import Proofs.Knuth.FromFour.Inequality

/-! A record of the 64th power of the logarithmic count, divided by
the depth, bounds the two shorter terms of the decoder separately. -/
namespace Knuth.Code
open Box Finset Real Filter
noncomputable section

def ratio (n : ℕ) := (load n)^64 / n

theorem small_of_bounded {C : ℝ} (hs : ∀ n, ratio n ≤ C) : SmallPrefixes := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop (100^64)),
    ht.eventually (eventually_ge_atTop (4^64*C))] with n hn hn' hn''
  have hp := prefixes_pos n
  let B := Nat.log 2 (24 * prefixes n)
  have he : (B:ℝ) ≤ 46 + 2*load n := by
    have H := log_bits (show 0 < 24*prefixes n by positivity)
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at H
    unfold B load
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)]
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have H : (B:ℝ)^64 ≤ (n:ℝ)^2 := by
    by_cases h : load n ≤ 24
    · exact (pow_le_pow_left₀ (by positivity) (show (B:ℝ) ≤ 100 by linarith) 64).trans
        (hn'.trans (by nlinarith))
    have hh := (div_le_iff₀ (show (0:ℝ)<n by linarith)).mp (hs n)
    refine (pow_le_pow_left₀ (by positivity) (show (B:ℝ) ≤ 4*load n by linarith) 64).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [← mul_assoc,sq]
    exact mul_le_mul_of_nonneg_right hn'' (by positivity)
  have H' : (B^32)^2 ≤ n^2 := by rw [← pow_mul];exact_mod_cast H
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) H'

theorem record (h : ¬SmallPrefixes) (N : ℕ) (T : ℝ) :
    ∃ m ≥ N, 0 < m ∧ 1 ≤ load m ∧ T ≤ load m ∧ (m:ℝ) ≤ (load m)^64 ∧
      ∀ i ≤ m, ratio i ≤ ratio m := by
  obtain ⟨j,_,hj⟩ := (range (N+1)).exists_max_image ratio (by simp)
  have big (C : ℝ) : ∃ n, C < ratio n := by
    by_contra! h'
    exact h (small_of_bounded h')
  obtain ⟨n,hn⟩ := big (max (ratio j) (max 1 (T^64)))
  obtain ⟨m,hmem,hm⟩ := (range (n+1)).exists_max_image ratio (by simp)
  have hmn := mem_range.mp hmem
  have H := hn.trans_le (hm n (mem_range.mpr (by omega)))
  rw [max_lt_iff,max_lt_iff] at H
  have hN : N < m := lt_of_not_ge fun le => H.1.not_ge (hj m (mem_range.mpr (by omega)))
  have hp : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hp' : (0:ℝ) < m := by linarith
  have hs : (m:ℝ) ≤ (load m)^64 := by
    have H' := (lt_div_iff₀ hp').mp H.2.1
    linarith
  have ht : T^64 < (load m)^64 := H.2.2.trans_le (div_le_self (pow_nonneg (load_nonneg m) 64) hp)
  refine ⟨m,hN.le,by omega,?_,le_of_pow_le_pow_left₀ (by decide) (load_nonneg _) ht.le,hs,?_⟩
  · exact le_of_pow_le_pow_left₀ (by decide : (64:ℕ) ≠ 0) (load_nonneg _)
      (by rw [one_pow];exact hp.trans hs)
  intro i hi
  exact hm i (mem_range.mpr (by omega))

theorem record_bound {m i : ℕ} (hm : 0 < m) (hi : 0 < i)
    (h : ratio i ≤ ratio m) {b : ℝ} (hb : 0 ≤ b) (hi' : (i:ℝ) ≤ b^64*m) :
    load i ≤ b*load m := by
  have H := (div_le_div_iff₀ (by positivity : (0:ℝ) < i) (by positivity : (0:ℝ) < m)).mp h
  apply le_of_pow_le_pow_left₀ (by decide : (64:ℕ) ≠ 0) (mul_nonneg hb (load_nonneg _))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m)
  rw [mul_pow]
  exact H.trans ((mul_le_mul_of_nonneg_left hi' (pow_nonneg (load_nonneg m) 64)).trans_eq (by ring))

theorem shorter {m w : ℕ} (hm : 12 ≤ m) (hw : 0 < w)
    (hw' : 2*w*10000^64 ≤ m) (hr : ∀ i ≤ m, ratio i ≤ ratio m) :
    load (m-m/3) ≤ (999/1000)*load m ∧ load (2*w) ≤ (1/10000)*load m := by
  constructor
  · apply record_bound (by omega) (by omega) (hr _ (Nat.sub_le _ _)) (by norm_num)
    have H : 4*(↑(m-m/3:ℕ):ℝ) ≤ 3*m := by
      exact_mod_cast (show 4*(m-m/3) ≤ 3*m by omega)
    have hb : (3/4:ℝ) ≤ (999/1000:ℝ)^64 := by norm_num
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) m)]
  have hwm : 2*w ≤ m := (Nat.le_mul_of_pos_right _ (by positivity)).trans hw'
  apply record_bound (by omega) (by omega) (hr _ hwm) (by norm_num)
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast hw'

end
end Knuth.Code
