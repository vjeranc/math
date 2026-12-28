import Proofs.Knuth.FromFour.Finite

/-!
For a dyadic mantissa the second factorial supplies a nonzero correction.
Bounds and subsequence extraction suffice. No irrationality theorem for
Euler's number is necessary.
-/
namespace Knuth
open Real Set Filter OMA.S_oeis_a242465 OMA.S_oeis_a242465.OneFour
open scoped Topology
noncomputable section

private theorem log2pow (n : ℕ) : logb 2 ((2:ℝ)^n) = n := by
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]

private theorem upper_factorial (n : ℕ) :
    logb 2 (↑(2^(n+1):ℕ).factorial : ℝ) ≤ ((2:ℝ)^(n+1))*(↑(n+1:ℕ)-1/2) := by
  let m := (2:ℕ)^n
  have he : (2^(n+1):ℕ) = m+m := by unfold m; rw [pow_succ,mul_two]
  have h := Nat.mul_le_mul (Nat.factorial_le_pow m) (Nat.ascFactorial_le_pow_add m m)
  rw [Nat.factorial_mul_ascFactorial] at h
  have h' : (↑(2^(n+1):ℕ).factorial : ℝ) ≤ ((2:ℝ)^n)^m * ((2:ℝ)^(n+1))^m := by
    exact_mod_cast (show (2^(n+1):ℕ).factorial ≤ ((2:ℕ)^n)^m * (2^(n+1))^m by
      rw [he]; exact h)
  refine (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h').trans ?_
  rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow _ ((2:ℝ)^(n+1)),
    log2pow,log2pow]
  unfold m
  push_cast
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem lower_factorial (N : ℕ) (hN : 0 < N) :
    (N:ℝ) * logb 2 N - 2*N ≤ logb 2 N.factorial := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hh : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
  have ht := Stirling.le_log_factorial_stirling hN.ne'
  have hl : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  unfold logb
  rw [← mul_div_assoc,div_sub' (by linarith : log 2 ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith [log_nonneg hp]

def correction (q z : ℕ) := logb 2 q.factorial / (2:ℝ)^z - z

theorem correction_bounds {q z : ℕ} (hz : 0 < z)
    (lo : 2^z ≤ q+1) (hi : q ≤ 2^z) : correction q z ∈ Icc (-3:ℝ) (-1/2) := by
  let N := (2:ℕ)^z
  have hn : 0 < N := by unfold N; positivity
  have he : (N:ℝ) = (2:ℝ)^z := by unfold N; push_cast; rfl
  have H : logb 2 N.factorial ≤ logb 2 (N * (q.factorial:ℝ)) := by
    apply logb_le_logb_of_le (by norm_num) (by positivity)
    have h₁ : N.factorial ≤ N * q.factorial := by
      rcases lt_or_eq_of_le lo with h|h
      · exact (Nat.factorial_le (show N ≤ q by omega)).trans (Nat.le_mul_of_pos_left _ hn)
      · change N = q+1 at h
        rw [h,Nat.factorial_succ]
    exact_mod_cast h₁
  rw [logb_mul (by positivity) (by positivity), he,log2pow] at H
  have ht := lower_factorial N hn
  rw [he, log2pow] at ht
  have hl : (z:ℝ) ≤ (2:ℝ)^z := by exact_mod_cast (Nat.lt_two_pow_self (n:=z)).le
  have hq : logb 2 q.factorial ≤ logb 2 N.factorial :=
    logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.factorial_le hi)
  have hu : logb 2 N.factorial ≤ (2:ℝ)^z*((z:ℝ)-1/2) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
    exact upper_factorial n
  unfold correction
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith

theorem at_integer_height {x : ℝ} (hx : x ∈ phases) {k z : ℕ} (hz : exp₂ (x+k) = z)
    (hpos : 1 < z) :
    ∃ q : ℕ, Reachable q ∧ 1 < q ∧ correction q z ∈ Icc (-3:ℝ) (-1/2) := by
  have h : tower (x+k) = (2:ℝ)^z := by
    change exp₂ (exp₂ (x+k)) = _
    rw [hz,enat]
  obtain ⟨q,hq,lo,hi⟩ := approximate (a:=(2:ℝ)^z-1) (b:=(2:ℝ)^z+1) hx k
    (by linarith) (by linarith)
  have h₁ : (2:ℝ)^z < (q:ℝ)+1+1 := by linarith
  have h₂ : (2:ℕ)^z < q+1+1 := by exact_mod_cast h₁
  have h₃ : q < (2:ℕ)^z+1 := by exact_mod_cast hi
  have h₄ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ z by omega)
  exact ⟨q,hq,by omega,correction_bounds (by omega) (by omega) (by omega)⟩


private theorem root_around {M : ℕ} (hm : 1 < M) (r : ℕ) {z : ℝ}
    (hz : z = logb 2 M / (2:ℝ)^r) :
    (2:ℝ)^z - 2 < root M r ∧ (root M r:ℝ) < (2:ℝ)^z+1 := by
  have hn : (1:ℝ) < M := by exact_mod_cast hm
  have he : tower (height M - r) = (2:ℝ)^z := by
    unfold tower height
    rw [rpow_sub (by norm_num),rpow_logb (by norm_num) (by norm_num)
      (Real.logb_pos (by norm_num) hn),rpow_natCast,hz]
  obtain ⟨hl,hu⟩ := raw_bounds (j:=r) hm
  rw [he] at hl hu
  constructor <;> linarith

theorem phase_after_roots {M r : ℕ → ℕ} {z : ℕ → ℝ} {a : ℕ → ℤ} {x : ℝ}
    (hm : ∀ i, 1 < M i ∧ Reachable (M i))
    (he : ∀ i, z i = logb 2 (M i) / (2:ℝ)^(r i))
    (hz : Tendsto z atTop atTop)
    (ht : Tendsto (fun i => (z i + logb 2 (z i)) - a i) atTop (𝓝 x)) :
    x ∈ phases := by
  let q := fun i => root (M i) (r i)
  obtain ⟨hq,hlim⟩ := height_after_floor (q:=q) hz (fun i => root_around (hm i).1 _ (he i))
  refine phase_limit (m:=fun i => (q i).factorial) (j:=a) ?_ ?_ ?_
  · filter_upwards [hq.eventually (eventually_gt_atTop 1)] with i hi
    exact ⟨hi.trans_le (Nat.self_le_factorial _),Reachable.factorial (reach_root (hm i).2 _)⟩
  · have hh := hz.atTop_add_atTop ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp hz)
    exact (tendsto_intCast_atTop_iff (R:=ℝ)).mp ((hh.atTop_add ht.neg).congr
      fun i => by simp only [Function.comp_apply]; ring)
  · simpa only [zero_add, sub_add_sub_cancel] using hlim.add ht

/-- An integer height 2^(x+k) yields arbitrarily many roots at an
integer offset from the main scale. The main term cancels, leaving
exactly the geometric sequence of scaled corrections. -/
theorem dyadic_ray {x : ℝ} (hx : x ∈ phases) {k M : ℕ} (hm : 0 < M)
    (he : (2:ℝ)^k * exp₂ x = M) (nr : NoRay) : False := by
  let z (i : ℕ) := 2^(i+1)*M
  have zpos (i : ℕ) : 1 < z i := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i+1 by omega)
    exact lt_of_lt_of_le (by omega : 1 < (2:ℕ)^(i+1)) (Nat.le_mul_of_pos_right _ hm)
  have hez (i : ℕ) : exp₂ (x + (↑(k+(i+1)):ℝ)) = z i := by
    rw [eadd,enat,pow_add]
    unfold z
    push_cast
    rw [← he]
    ring
  choose q hq hq' hc using fun i => at_integer_height hx (hez i) (zpos i)
  obtain ⟨a,ha,φ,hφ,ha'⟩ := isCompact_Icc.tendsto_subseq hc
  change Tendsto (fun i => correction (q (φ i)) (z (φ i))) atTop (𝓝 a) at ha'
  apply nr x a 1 (by linarith [ha.2]) (by decide)
  intro j
  rw [pow_one]
  let Z := fun i => z (φ i)
  let V := fun i => (Z i:ℝ)/(2:ℝ)^j
  let R := fun i => correction (q (φ i)) (Z i)/(2:ℝ)^j
  let W := fun i => V i + R i
  have hφt := hφ.tendsto_atTop
  have hV : Tendsto V atTop atTop := by
    have ht : Tendsto Z atTop atTop := by
      refine tendsto_atTop_mono (f:=φ) (fun i => ?_) hφt
      exact (Nat.lt_two_pow_self (n:=φ i)).le.trans
        ((Nat.pow_le_pow_right (by decide) (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ hm))
    exact (tendsto_natCast_atTop_iff.mpr ht : Tendsto (fun i => (Z i:ℝ)) atTop atTop).atTop_div_const
      (by positivity)
  have hR : Tendsto R atTop (𝓝 (a/(2:ℝ)^j)) := ha'.div_const _
  have hW : Tendsto W atTop atTop := hV.atTop_add hR
  have hdelta : Tendsto (fun i => logb 2 (W i) - logb 2 (V i)) atTop (𝓝 0) := by
    apply log_delta hW hV
    have hh := (hR.div_atTop hV).const_add 1
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [hV.eventually (eventually_gt_atTop 0)] with i hi
    unfold W
    rw [add_div,div_self hi.ne']
  let A (i : ℕ) : ℤ := ↑(2^(φ i+1-j)*M : ℕ) + (↑(k+(φ i+1)):ℤ) - j
  refine phase_after_roots (M:=fun i => (q (φ i)).factorial) (r:=fun i => Z i+j) (a:=A)
    (fun i => ⟨(hq' _).trans_le (Nat.self_le_factorial _),Reachable.factorial (hq _)⟩)
    ?_ hW ?_
  · intro i
    unfold W V R correction
    rw [pow_add]
    field_simp
    ring
  have hl := (hR.const_add x).add hdelta
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [hφt.eventually (eventually_ge_atTop j)] with i hi
  have hu : V i = (↑(2^(φ i+1-j)*M : ℕ):ℝ) := by
    unfold V Z z
    push_cast
    rw [div_eq_iff (by positivity)]
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : j ≤ φ i+1),pow_add]
    ring
  have hlog : logb 2 (V i) = x + (↑(k+(φ i+1)):ℝ) - j := by
    unfold V Z
    rw [← hez, logb_div (ep _).ne' (by positivity), log2pow, exp₂, logb_rpow (by norm_num)
      (by norm_num)]
  rw [hlog]
  change x + R i + _ = V i + R i + logb 2 (W i) - _
  rw [hu]
  unfold A
  push_cast
  ring


theorem phase_exists : phases.Nonempty := by
  have H (i : ℕ) : ∃ n : ℕ, i + 4 ≤ n ∧ Reachable n := by
    induction i with
    | zero => exact ⟨4,le_rfl,by simpa using Reachable.four⟩
    | succ i ih =>
      obtain ⟨n,hn,hr⟩ := ih
      have hh := Nat.lt_factorial_self (n:=n) (by omega)
      exact ⟨n.factorial,by omega,Reachable.factorial hr⟩
  choose n hn hr using H
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono (f:=id)
    (fun i => (Nat.le_add_right i 4).trans (hn i)) tendsto_id
  have hL : Tendsto (fun i => height (n i)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
      ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp (tendsto_natCast_atTop_iff.mpr ht))
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun i => Int.fract (height (n i))) (fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  exact ⟨x,phase_limit (m:=n ∘ φ) (j:=fun i => ⌊height (n (φ i))⌋)
    (Eventually.of_forall fun i => ⟨by have := hn (φ i); simp only [Function.comp_apply]; omega,
      hr _⟩) (tendsto_floor_atTop.comp (hL.comp hφ.tendsto_atTop)) hx⟩

theorem phases_infinite (nr : NoRay) : (phases ∩ Icc 0 1).Infinite := by
  intro hf
  obtain ⟨x,hx⟩ := phase_exists
  obtain ⟨k,M,hm,he⟩ := dyadic hf hx
  exact dyadic_ray hx hm he nr

/-- Unconditional lower bound on the complexity of reachable phases. -/
theorem not_prefixBound : ¬ PrefixBound := by
  intro pb
  have nr := no_ray pb
  exact phase_contradiction (phases_infinite nr) pb nr

theorem one_four_of_prefix (sparse : phases ≠ univ → PrefixBound) :
    ∀ n : ℕ, 0 < n → Reachable (n:ℝ) :=
  universal_of_full (by by_contra h; exact not_prefixBound (sparse h))

end
end Knuth
