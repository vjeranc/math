import Math.Knuth.Cost
import Proofs.Knuth.FromFour.Bridge

/-! Translate the binary grid by one periodic point near zero.
Every sufficiently interior digit stays uniformly away from a boundary. -/
namespace Knuth.Code
open Box Filter Set
open scoped Topology
noncomputable section

def coord (a x : ℝ) := exp₂ x - a

def Guard (a : ℝ) (H : ℕ) :=
  ∀ s ≥ H, ∀ x ∈ witnesses (s+H), ∀ z : ℤ,
    256 * width H ≤ |(2:ℝ)^s * coord a x - z|

private theorem near_tails {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, ∀ s ≥ J, ∀ x ∈ witnesses (s+J), ∃ y ∈ tails, |(2:ℝ)^s*exp₂ x-y| < ε := by
  by_contra! h
  choose s hs x hx neg using h
  obtain ⟨t,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (fun i => (hx i).1)
  obtain ⟨y,_,ψ,hψ,hy⟩ := isCompact_Icc.tendsto_subseq
    (fun i => tail_unit (s (φ i)) (exp₂ (x (φ i))))
  let g := φ ∘ ψ
  have hg : Tendsto g atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hh : y ∈ pool :=
    middle_limit (s:=s ∘ g) (t:=g) (u:=x ∘ g) (fun i => hx _)
      (ht.comp hψ.tendsto_atTop) ((tendsto_atTop_mono hs tendsto_id).comp hg) hg hy
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hy ε he).exists
  have H := neg (g i) _ (shift_tails hh.2 0 (-cell (s (g i)) (exp₂ (x (g i)))))
  rw [pow_zero,one_mul,Int.cast_neg,sub_neg_eq_add,add_comm y,← sub_sub] at H
  rw [Real.dist_eq] at hi
  exact (not_lt_of_ge H) hi

private theorem isolation (nr : NoRay) : ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ tails, y ≠ 0 → ε ≤ |y| := by
  by_contra! h
  have hl : (0:ℝ) ∈ limits tails := by
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨y,hy,hy',hh⟩ := h ε he
    exact ⟨y,⟨hy,hy'⟩,by simpa [Real.dist_eq] using hh⟩
  exact periodic_ray hl (by decide : 0 < 1) ⟨0,by norm_num⟩ nr

private theorem rotate {a : ℝ} {p : ℕ} (hp : 0 < p) (ha : (2:ℝ)^p*a = a+1)
    (s : ℕ) : ∃ r ≤ p, ∃ z : ℤ, (2:ℝ)^r*((2:ℝ)^s*a) = a+z := by
  have H (k : ℕ) : ∃ z : ℤ, (2:ℝ)^(p*k)*a = a+z := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨1+(2:ℤ)^p*z,?_⟩
      rw [Nat.mul_succ,pow_add,mul_comm _ ((2:ℝ)^p),mul_assoc,hz,mul_add,ha]
      push_cast
      ring
  obtain ⟨z,hz⟩ := H (s/p+1)
  have he := Nat.mod_add_div s p
  have hr := Nat.mod_lt s hp
  refine ⟨p-s%p,Nat.sub_le _ _,z,?_⟩
  rw [← mul_assoc,← pow_add,show p-s%p+s=p*(s/p+1) by rw [Nat.mul_succ]; omega,hz]

theorem guard_exists (hs : Sublinear) :
    ∃ a : ℝ, ∃ H ≥ 10, Guard a H := by
  obtain ⟨ε,he,his⟩ := isolation (no_ray_sublinear hs)
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (2/ε+1) (by norm_num : (1:ℝ)<2)
  have h₁ : 1 < (2:ℝ)^p := by linarith [show (0:ℝ)<2/ε by positivity]
  have h₂ : 0 < p := Nat.pos_of_ne_zero (by intro h; rw [h,pow_zero] at h₁; linarith)
  let a := 1/((2:ℝ)^p-1)
  have ha : 0 < a := one_div_pos.mpr (by linarith)
  have ha' : 2*a < ε := by
    unfold a
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < (2:ℝ)^p-1)]
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ he] at hp
    linarith
  have har : (2:ℝ)^p*a = a+1 := by
    have := div_mul_cancel₀ (1:ℝ) (by linarith : (2:ℝ)^p-1 ≠ 0)
    unfold a
    linarith
  let e := a / (4*2^p)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨J,hJ⟩ := near_tails ep
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (256/e) (by norm_num : (1:ℝ)<2)
  let H := N+J+10
  have hH : 256*width H ≤ e := by
    rw [width,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ ep] at hN
    exact hN.le.trans (by rw [mul_comm e]; gcongr; norm_num; unfold H; omega)
  refine ⟨a,H,by unfold H; omega,?_⟩
  intro s h x hx z
  have hj : J ≤ H := by unfold H; omega
  obtain ⟨v,hv,hd⟩ := hJ s (by omega) x (witness_mono (by omega) hx)
  obtain ⟨r,hr,l,hl⟩ := rotate h₂ har s
  by_contra! hn
  let w := (2:ℝ)^r*v-↑((2:ℤ)^r*z+l)
  have hw : w ∈ tails := shift_tails hv r _
  have gap : |w-a| ≤ a/2 := by
    have hh : |v - ((2:ℝ)^s*a + z)| ≤ 2*e := by
      unfold coord at hn
      rw [mul_sub,abs_lt] at hn
      rw [abs_lt] at hd
      rw [abs_le]
      constructor <;> linarith
    have eq : w-a = (2:ℝ)^r * (v-((2:ℝ)^s*a+z)) := by
      unfold w
      push_cast
      rw [mul_sub,mul_add,hl]
      ring
    rw [eq,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^r)]
    refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr) hh
      (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold e
    field_simp
    ring
  rw [abs_le] at gap
  have hw' : 0 < w := by linarith
  have := his w hw hw'.ne'
  rw [abs_of_pos hw'] at this
  linarith

end
end Knuth.Code
