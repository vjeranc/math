import Proofs.Knuth.FromFour.Shift

/-! Uniform finite estimates. The much finer inverse bound uses that
log(q!) / q is increasing, so no accurate Stirling remainder is needed. -/
namespace Knuth.Code
open Box Real Set OMA.S_oeis_a242465 OMA.S_oeis_a242465.OneFour
noncomputable section

def zed (k : ℕ) (x : ℝ) := (2:ℝ)^k * exp₂ x
def base (k : ℕ) (x : ℝ) := ⌊exp₂ (zed k x)⌋₊
def out (k : ℕ) (x : ℝ) := height (base k x).factorial

structure Window (m k : ℕ) : Prop where
  large : 10 ≤ k
  le : k ≤ m
  high : m ≤ 4*k

variable {m k : ℕ} {x y : ℝ}

theorem logtwo : 1/2 ≤ log 2 := by
  have H := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at H
  linarith

private theorem log_bound {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    (logb 2 a - logb 2 b)*b ≤ 2*(a-b) := by
  have ha := hb.trans_le h
  have H := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne',le_sub_iff_add_le,le_div_iff₀ hb] at H
  have h₀ : 0 ≤ a-b := sub_nonneg.mpr h
  unfold logb
  rw [← sub_div,div_mul_eq_mul_div,div_le_iff₀ (by linarith [logtwo] : 0 < log 2)]
  nlinarith [mul_le_mul_of_nonneg_left logtwo h₀]

private theorem upper_log (q : ℕ) (_hq : 1 < q) :
    logb 2 q.factorial ≤ q * logb 2 q := by
  have h : (q.factorial:ℝ) ≤ (q:ℝ)^q := by exact_mod_cast Nat.factorial_le_pow q
  exact (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h).trans_eq
    (logb_pow _ _ _)

private theorem precise {q r : ℕ} (hr : 1 < r) (h : r ≤ q) :
    logb 2 q - logb 2 r ≤ height q.factorial - height r.factorial := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have hr' : (0:ℝ) < r := by positivity
  have hf : 0 < logb 2 r.factorial := logb_pos (by norm_num)
    (by exact_mod_cast Nat.one_lt_factorial.mpr hr)
  have hq : 0 < logb 2 (r+d).factorial := logb_pos (by norm_num)
    (by exact_mod_cast Nat.one_lt_factorial.mpr (show 1 < r+d by omega))
  have hl : r.factorial*r^d ≤ (r+d).factorial := by
    rw [← Nat.factorial_mul_ascFactorial]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ r) d).trans
      (Nat.pow_succ_le_ascFactorial _ _))
  have H := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity)
    (show (r.factorial:ℝ)*(r:ℝ)^d ≤ (↑(r+d).factorial:ℝ) by exact_mod_cast hl)
  rw [logb_mul (by positivity) (by positivity),logb_pow] at H
  unfold height
  rw [← logb_div (by positivity) hr'.ne', ← logb_div hq.ne' hf.ne']
  apply logb_le_logb_of_le (by norm_num) (by positivity)
  rw [div_le_div_iff₀ hr' hf,Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left H hr'.le,
    mul_le_mul_of_nonneg_left (upper_log r hr) (Nat.cast_nonneg (α:=ℝ) d)]

private theorem zed_low (hx : x ∈ Icc (0:ℝ) 1) (k : ℕ) :
    (2:ℝ)^k ≤ zed k x :=
  le_mul_of_one_le_right (by positivity) (one_le_rpow (by norm_num) hx.1)

private theorem room (hw : Window m k) (hx : x ∈ Icc (0:ℝ) 1) :
    (m:ℝ)+10 ≤ zed k x := by
  have H (i : ℕ) (hi : 10 ≤ i) : 4*i+10 ≤ 2^i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  apply le_trans _ (zed_low hx k)
  exact_mod_cast (show m+10 ≤ 2^k from (Nat.add_le_add_right hw.high _).trans (H k hw.large))

private theorem base_bounds (hw : Window m k) (hx : x ∈ Icc (0:ℝ) 1) :
    1 < base k x ∧ logb 2 (base k x) ≤ zed k x ∧
    zed k x - logb 2 (base k x) ≤ 2 * width m := by
  have hp := hw.large
  have h₁ := hw.le
  have hl : (2:ℝ)^m ≤ exp₂ (zed k x) := by
    rw [← enat]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [room hw hx])
  have hb : 2^m ≤ base k x := Nat.le_floor (by push_cast; exact hl)
  have hb' : (2:ℝ)^m ≤ base k x := by exact_mod_cast hb
  have hq : 1 < base k x :=
    lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)) hb
  have hq' := Nat.floor_le (ep (zed k x)).le
  change (base k x:ℝ) ≤ _ at hq'
  have he : logb 2 (exp₂ (zed k x)) = zed k x := logb_rpow (by norm_num) (by norm_num)
  have ha : logb 2 (base k x) ≤ zed k x :=
    (logb_le_logb_of_le (by norm_num) (by positivity) hq').trans_eq he
  refine ⟨hq,ha,?_⟩
  have H := log_bound (by positivity) hq'
  rw [he] at H
  rw [width,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hh : exp₂ (zed k x) < base k x + (1:ℝ) := Nat.lt_floor_add_one _
  linarith [mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr ha)]

theorem width_one (m : ℕ) : width m ≤ 1 := by
  simpa [width] using width_anti (Nat.zero_le m)

theorem coarse (hw : Window m k) (hx : x ∈ Icc (0:ℝ) 1) :
    |out k x - (k + zed k x + x)| ≤ 20 * width k ∧ (m:ℝ) ≤ out k x := by
  obtain ⟨hq,h₁,h₂⟩ := base_bounds hw hx
  let q := base k x
  let z := zed k x
  let u := logb 2 q - 2
  have hz : (m:ℝ)+10 ≤ z := room hw hx
  have hu : z-4 ≤ u := by unfold u q z; linarith [width_one m]
  have hu' : u ≤ z := by unfold u; exact (sub_le_self _ (by norm_num)).trans h₁
  have h₀ : 1 ≤ u := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hup := zero_lt_one.trans_le h₀
  have hqp : (0:ℝ) < q := by unfold q; positivity
  have logz : logb 2 z = k+x := by
    have H : z = exp₂ (k+x) := by rw [eadd,enat]; rfl
    rw [H,exp₂,logb_rpow (by norm_num) (by norm_num)]
  have hl : q*u ≤ logb 2 q.factorial := by
    unfold u
    linarith [lower_factorial q (by unfold q; omega)]
  have hlow := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hl
  rw [logb_mul hqp.ne' hup.ne'] at hlow
  have hh := (upper_log q hq).trans (mul_le_mul_of_nonneg_left h₁ hqp.le)
  have hhigh := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    ((mul_pos hqp hup).trans_le hl) hh
  rw [logb_mul hqp.ne' (hup.trans_le hu').ne',logz] at hhigh
  have hgap : k+x-logb 2 u ≤ 16*width k := by
    have H := log_bound hup hu'
    rw [logz] at H
    have H' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hup hu'
    rw [logz] at H'
    have h₃ : (2:ℝ)^k ≤ 2*u := by
      have hh' : (2:ℝ)^k ≤ z := zed_low hx k
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    rw [width,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr H')]
  change |logb 2 (logb 2 q.factorial) - (k+z+x)| ≤ _ ∧ _ ≤ logb 2 (logb 2 q.factorial)
  change logb 2 q ≤ z at h₁
  change z - logb 2 q ≤ _ at h₂
  rw [abs_le]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith [width_anti hw.le,width_pos k,logb_nonneg
    (by norm_num : (1:ℝ) < 2) h₀,width_one m]

theorem fine (hw : Window m k) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |zed k x - zed k y| ≤ |out k x - out k y| + 2 * width m := by
  obtain ⟨hqx,hx₁,hx₂⟩ := base_bounds hw hx
  obtain ⟨hqy,hy₁,hy₂⟩ := base_bounds hw hy
  have H : |logb 2 (base k x) - logb 2 (base k y)| ≤ |out k x - out k y| := by
    rcases le_total (base k y) (base k x) with h|h
    · have h' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
        (by positivity) (show (base k y:ℝ) ≤ base k x by exact_mod_cast h)
      rw [abs_of_nonneg (sub_nonneg.mpr h')]
      exact (precise hqy h).trans (le_abs_self _)
    have h' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by positivity) (show (base k x:ℝ) ≤ base k y by exact_mod_cast h)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h'),abs_sub_comm (out k x)]
    exact (precise hqx h).trans (le_abs_self _)
  rw [abs_le] at H ⊢
  constructor <;> linarith

theorem finite_step (hw : Window m k) (hx : x ∈ witnesses m) :
    Int.fract (out k x) ∈ witnesses m := by
  have ho := (coarse hw hx.1).2
  have hb := (base_bounds hw hx.1).1
  obtain ⟨M,hM,hr,j,hj,he⟩ := hx.2
  let r := (j-k).toNat
  have eq : tower (height M - r) = exp₂ (zed k x) := by
    have hr' : (r:ℤ) = j-k := Int.toNat_of_nonneg (by have := hw.le; omega)
    rw [show height M - (r:ℝ) = k+x by
      rw [← Int.cast_natCast r,hr',Int.cast_sub,Int.cast_natCast]; linarith]
    change exp₂ (exp₂ (k+x)) = _
    rw [eadd,enat]
    rfl
  have heq : base k x = root M r := by
    unfold base
    rw [← eq,Nat.floor_eq_iff (by unfold tower; positivity)]
    exact raw_bounds hM
  have ha : Reachable (base k x) := heq ▸ reach_root hr r
  exact ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,_,Nat.one_lt_factorial.mpr hb,
    Reachable.factorial ha,⌊out k x⌋,Int.le_floor.mpr (by push_cast; exact ho),rfl⟩

end
end Knuth.Code
