import Proofs.Knuth.FromFour.SideInfo

namespace Knuth.Code
open Box Finset Real
noncomputable section
open Classical

def load (n : ℕ) := log (prefixes n : ℝ)
def factor (H : ℕ) : ℝ := 1120*H

theorem prefixes_pos (n : ℕ) : 0 < prefixes n := by
  obtain ⟨S,hc,hm⟩ := cover_phases n
  obtain ⟨x,hx⟩ := phase_exists
  have H := hm (Int.fract x) ⟨phases_fract hx,Int.fract_nonneg _,by
    linarith [Int.fract_lt_one x]⟩
  have hh : 0 < S.card := card_pos.mpr ⟨_,H⟩
  omega

theorem load_nonneg (n : ℕ) : 0 ≤ load n :=
  log_nonneg (by exact_mod_cast (show 1 ≤ prefixes n from prefixes_pos n))

theorem log_bits {q : ℕ} (h : 0 < q) : (Nat.log 2 q : ℝ) ≤ 2 * log q := by
  have h₀ : (2:ℝ)^(Nat.log 2 q) ≤ q := by exact_mod_cast Nat.pow_log_le_self 2 h.ne'
  have H := log_le_log (by positivity) h₀
  rw [log_pow] at H
  linarith [mul_le_mul_of_nonneg_left logtwo (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 q))]

variable {m w H i D : ℕ} {a x δ η : ℝ} {X : Finset ℝ}

private theorem dict_bits (hm : 1 ≤ m) (hb : 1 ≤ load m) (hl : (m:ℝ) ≤ (load m)^64) :
    (↑(Nat.log 2 ((m+1)*prefixes m)+1):ℝ) ≤ 140 * load m := by
  have hp := prefixes_pos m
  have hq : 0 < (m+1)*prefixes m := by positivity
  have h := log_bits hq
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_add,Nat.cast_one] at h
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := log_le_log (by positivity : 0 < (m:ℝ)+1)
    (show (m:ℝ)+1 ≤ 2*(load m)^64 by linarith)
  have hl' : 0 < load m := zero_lt_one.trans_le hb
  rw [log_mul (by norm_num) (by positivity),log_pow] at h₁
  rw [Nat.cast_ofNat] at h₁
  rw [Nat.cast_add,Nat.cast_one]
  change _ ≤ 2*(log ((m:ℝ)+1) + load m) at h
  linarith [log_le_sub_one_of_pos hl',log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem error_count (hw : 0 < w) (hm : 1 ≤ m) (hb : 1 ≤ load m) (hl : (m:ℝ) ≤ (load m)^64)
    (hc : X.card = prefixes m) (f : ℝ → ℝ) (x : ℝ) (hi : H+w ≤ i) :
    (((range w).filter fun j => error X f m w H (m/3+j) i x).card:ℝ) ≤ factor H*load m := by
  let B := Nat.log 2 ((m+1)*prefixes m)+1
  let W := dictionary X f m
  have hW : W.card ≤ 2^B :=
    (dict_size X f m).trans (by rw [hc];exact (Nat.lt_pow_succ_log_self (by decide) _).le)
  have H' := count_bad hW (2*H) w (i:=i-H+m/3) (by omega : w ≤ i-H+m/3) w (f x)
  have eq : 2*((w+w)*(2*H*B)) = 8*H*B*w := by ring
  rw [eq] at H'
  have hs := Nat.le_of_mul_le_mul_right H' hw
  have he (j : ℕ) : error X f m w H (m/3+j) i x ↔ Bad W w (2*H) (i-H+m/3+j) (f x) := by
    unfold error
    rw [add_assoc]
  simp_rw [he]
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  unfold factor
  have H₁ : (B:ℝ) ≤ 140 * load m := dict_bits hm hb hl
  linarith [mul_le_mul_of_nonneg_left H₁ (Nat.cast_nonneg (α:=ℝ) H)]

/-- The finite compression inequality, with all constants fixed before
choosing the horizon. Only the two shorter prefix counts occur on the right. -/
theorem shrink (g : Guard a H) (hH : 10 ≤ H) (hw : H ≤ w) (hm : 12*w ≤ m)
    (hb : 1 ≤ load m) (hl : (m:ℝ) ≤ (load m)^64) (h : Tariff δ η D)
    (he : factor H * load m * D ≤ w*δ)
    (he' : m*(factor H * load m)*η ≤ w*δ*load m) :
    (1-3*δ)*load m ≤ load (m-m/3) + load (2*w) + log (overhead H) := by
  obtain ⟨X,hc,hX,hu⟩ := representatives m
  have hx : X.Nonempty := card_pos.mp (by rw [hc]; exact prefixes_pos _)
  let n := m-m/3
  let C := (prefixes n:ℝ) * (prefixes (2*w) * (overhead H:ℝ))
  have p := prefixes_pos n
  have q := prefixes_pos (2*w)
  have t : 0 < overhead H := by unfold overhead; positivity
  have hC : 0 < C := by unfold C; positivity
  have hn : n ≤ m := Nat.sub_le _ _
  have window (j : ℕ) (hj : j ∈ range w) : Window m (m/3+j) := by
    have := mem_range.mp hj
    constructor <;> omega
  have h₁ : (1-3*δ)*log X.card ≤ log C := by
    apply compression (l:=2*w) (m:=m) (w:=w) (E:=factor H * load m)
      (b:=fun j => error X (coord a) m w H (m/3+j)) (f:=coord a)
      h hx (by omega) (by omega) _ _ he _ hC (fun j => key a H m n (2*w) (m/3+j))
    · intro j hj
      unfold C
      exact_mod_cast key_count (a:=a) (H:=H) (window j hj) hn (show 2*w ≤ m by omega) hX
    · intro j hj u _
      have hj' := mem_range.mp hj
      exact key_reads g (window j hj) (by omega) (by unfold n;omega) (by unfold n;omega)
        (by omega) hX hu u
    · intro x _ i hi
      have := (mem_Ico.mp hi).1
      exact error_count (by omega) (by omega) hb hl hc _ _ (by omega)
    · unfold factor
      exact mul_nonneg (by positivity) (load_nonneg _)
    · rw [hc]; exact he'
  rw [hc] at h₁
  unfold C at h₁
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    ← add_assoc] at h₁
  exact h₁

end
end Knuth.Code
