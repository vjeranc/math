import Proofs.Knuth.FromFour.Phases
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-! Factorial phase transfer for arbitrary convergent sequences of lifts. -/
namespace Knuth
open OMA.S_oeis_a242465 Real Filter
open scoped Topology
noncomputable section

private theorem log_factorial_bounds {q : ℕ} (h : 1 < q) :
    1 - 1 / log q ≤ log q.factorial / (q * log q) ∧
    log q.factorial / (q * log q) ≤ 1 := by
  have hq : (1:ℝ) < q := by exact_mod_cast h
  have hl := log_pos hq
  have hp : (0:ℝ) < q * log q := by positivity
  have hh : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
  have ht := Stirling.le_log_factorial_stirling (n:=q) (by omega)
  constructor
  · rw [le_div_iff₀ hp, sub_mul, one_mul, mul_left_comm (1 / log (q:ℝ)),
      one_div, inv_mul_cancel₀ hl.ne']
    linarith
  rw [div_le_one hp]
  have h₁ := log_le_log (by positivity : 0 < (q.factorial:ℝ))
    (show (q.factorial:ℝ) ≤ (q:ℝ)^q by exact_mod_cast Nat.factorial_le_pow q)
  rwa [log_pow] at h₁

/-- Stirling to the accuracy needed in the limiting dynamics. -/
theorem factorial_height :
    Tendsto (fun q : ℕ => height q.factorial - (logb 2 q + height q)) atTop (𝓝 0) := by
  have h₁ := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₂ : Tendsto (fun q : ℕ => log q.factorial / (q * log q)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g:=fun q : ℕ => 1 - 1/log q) (h:=fun _ => 1) ?_ tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (h₁.const_div_atTop 1)
    · filter_upwards [eventually_gt_atTop 1] with q hq using (log_factorial_bounds hq).1
    · filter_upwards [eventually_gt_atTop 1] with q hq using (log_factorial_bounds hq).2
  have h₃ := h₂.logb (b:=2) (by norm_num)
  rw [Real.logb_one] at h₃
  apply h₃.congr'
  filter_upwards [eventually_gt_atTop 1] with q hq
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hf : (1:ℝ) < q.factorial := by exact_mod_cast hq.trans_le (Nat.self_le_factorial q)
  have he : log q.factorial / (q * log q) =
      logb 2 q.factorial / (q * logb 2 q) := by
    unfold logb
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    field_simp
  have hx := Real.logb_pos (by norm_num : (1:ℝ) < 2) hq'
  have hy := Real.logb_pos (by norm_num : (1:ℝ) < 2) hf
  unfold height
  rw [he, Real.logb_div hy.ne' (by positivity),
    Real.logb_mul (show (q:ℝ) ≠ 0 by positivity) hx.ne']

theorem log_delta {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hg : Tendsto g atTop atTop) (h : Tendsto (fun n => f n / g n) atTop (𝓝 1)) :
    Tendsto (fun n => logb 2 (f n) - logb 2 (g n)) atTop (𝓝 0) := by
  have hh := h.logb (b:=2) (by norm_num)
  rw [Real.logb_one] at hh
  apply hh.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0),
    hg.eventually (eventually_gt_atTop 0)] with n a b using Real.logb_div a.ne' b.ne'

theorem height_after_floor {z : ℕ → ℝ} {q : ℕ → ℕ} (hz : Tendsto z atTop atTop)
    (h : ∀ n, (2:ℝ)^(z n) - 2 < q n ∧ (q n : ℝ) < (2:ℝ)^(z n) + 1) :
    Tendsto q atTop atTop ∧
    Tendsto (fun n => height (q n).factorial - (z n + logb 2 (z n))) atTop (𝓝 0) := by
  let u := fun n => (2:ℝ)^(z n)
  have hu : Tendsto u atTop atTop := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hz
  have hq : Tendsto (fun n => (q n : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hu.eventually (eventually_ge_atTop (b+2))] with i hi
    have hh : u i - 2 < q i := (h i).1
    linarith
  have hqn : Tendsto q atTop atTop := tendsto_natCast_atTop_iff.mp hq
  refine ⟨hqn,?_⟩
  have h₁ : Tendsto (fun n => (q n:ℝ)/u n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g:=fun i => 1 - 2 / u i) (h:=fun i => 1 + 1 / u i) ?_ ?_ ?_ ?_
    · simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (hu.const_div_atTop 2)
    · simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (hu.const_div_atTop 1)
    · refine Eventually.of_forall fun i => ?_
      have hp : 0 < u i := by unfold u; positivity
      rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne',one_mul]
      exact (h i).1.le
    · refine Eventually.of_forall fun i => ?_
      have hp : 0 < u i := by unfold u; positivity
      rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',one_mul]
      exact (h i).2.le
  have h₂ : Tendsto (fun n => logb 2 (q n) - z n) atTop (𝓝 0) := by
    simpa only [u, logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num)] using log_delta hq hu h₁
  have h₃ : Tendsto (fun n => logb 2 (q n) / z n) atTop (𝓝 1) := by
    have hh := (h₂.div_atTop hz).add_const 1
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop 0)] with i hi
    rw [sub_div, div_self hi.ne', sub_add_cancel]
  have h₄ := log_delta ((tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp hq) hz h₃
  have he := ((factorial_height.comp hqn).add h₂).add h₄
  rw [zero_add, zero_add] at he
  refine he.congr fun i => ?_
  simp only [Function.comp_apply,height]
  ring


/-- Combined transfer rules (1) and (2) in the draft. The translating
integers a may be any choice giving a convergent real lift. -/
theorem transfer {t : ℕ → ℝ} {k : ℕ → ℕ} {a : ℕ → ℤ} {x y : ℝ}
    (ht : ∀ n, t n ∈ phases) (hx : Tendsto t atTop (𝓝 x)) (hk : Tendsto k atTop atTop)
    (hy : Tendsto (fun n => (2:ℝ)^(k n) * (2:ℝ)^(t n) - a n) atTop (𝓝 y)) :
    x + y ∈ phases := by
  let z := fun n => (2:ℝ)^(k n) * (2:ℝ)^(t n)
  have he (n : ℕ) : z n = (2:ℝ)^(t n + k n) := by
    rw [rpow_add (by norm_num), rpow_natCast, mul_comm]
  have hz : Tendsto z atTop atTop := by
    refine ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      ((tendsto_natCast_atTop_iff.mpr hk : Tendsto (fun n => (k n:ℝ)) atTop atTop).atTop_add
        hx)).congr fun n => ?_
    simp only [Function.comp_apply, he, add_comm]
  have hq (n : ℕ) : ∃ q : ℕ, Reachable q ∧ (2:ℝ)^(z n) - 2 < q ∧ (q:ℝ) < (2:ℝ)^(z n) + 1 := by
    rw [he]
    obtain ⟨q,hr,lo,hi⟩ := approximate (a:=tower (t n + k n)-1)
      (b:=tower (t n + k n)+1) (ht n) (k n) (by linarith) (by linarith)
    exact ⟨q,hr,by unfold tower at lo; linarith,hi⟩
  choose q hr hq using hq
  obtain ⟨hqtop,herr⟩ := height_after_floor hz hq
  have ha : Tendsto (fun n => (a n:ℝ)) atTop atTop := by
    exact (hz.atTop_add hy.neg).congr fun n => by unfold z; ring
  refine phase_limit (m:=fun n => (q n).factorial) (j:=fun n => a n + (k n:ℤ)) ?_ ?_ ?_
  · filter_upwards [hqtop.eventually (eventually_gt_atTop 1)] with n hn
    exact ⟨hn.trans_le (Nat.self_le_factorial _), Reachable.factorial (hr n)⟩
  · apply (tendsto_intCast_atTop_iff (R:=ℝ)).mp
    simp only [Int.cast_add,Int.cast_natCast]
    exact ha.atTop_add_atTop (tendsto_natCast_atTop_iff.mpr hk)
  · have H := herr.add (hx.add hy)
    rw [zero_add] at H
    refine H.congr fun n => ?_
    have he' : logb 2 (z n) = t n + k n := by
      rw [he, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [he']
    push_cast
    unfold z
    ring

end
end Knuth
