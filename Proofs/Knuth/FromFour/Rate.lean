import Proofs.Knuth.FromFour.Upper

namespace Knuth.Box
open Finset Filter
open scoped Topology
noncomputable section
open Classical

variable {a b e D M : ℝ} {d m r J : ℕ}

private theorem maximal (h : 1 < a) (hr : Rich a pool) :
    ∃ b : ℝ, 1 < b ∧ Rich b pool ∧ ∀ c > b, ∃ d : ℕ, 0 < d ∧ (grid pool d).card ≤ c^d := by
  let S := {t : ℝ | Rich t pool}
  have hc : IsClosed S := by
    have H : S = ⋂ i : ℕ, {t : ℝ | t^i ≤ 8*(grid pool i).card} := by
      ext t
      simp only [S, Rich, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [H]
    exact isClosed_iInter fun i => isClosed_le (continuous_id.pow i) continuous_const
  have hb : BddAbove S := ⟨8*(grid pool 1).card,fun t ht => by simpa using ht 1⟩
  have hsup := hc.csSup_mem ⟨a,hr⟩ hb
  refine ⟨sSup S,h.trans_le (le_csSup hb hr),hsup,fun c h' => ?_⟩
  have hn : ¬ Rich c pool := fun H => (not_le_of_gt h') (le_csSup hb H)
  unfold Rich at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have hz : i ≠ 0 := by
    intro hi'
    subst i
    have he := hr 0
    rw [pow_zero] at hi he
    linarith
  exact ⟨i,Nat.pos_of_ne_zero hz,by linarith⟩

private theorem compare_rates {A B C : ℝ} (hb : 0 < B) (hc : 1 ≤ C) (hd : 0 < d)
    (h : ∀ k : ℕ, 0 < k → d ∣ k → A^k ≤ C*B^k) : A ≤ B := by
  by_contra! hA
  have hr : 1 < (A/B)^d := one_lt_pow₀ ((one_lt_div hb).mpr hA) hd.ne'
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt C hr
  have hn : l ≠ 0 := by intro hl'; rw [hl',pow_zero] at hl; linarith
  rw [← pow_mul,div_pow,lt_div_iff₀ (by positivity)] at hl
  exact (not_le_of_gt hl) (h (d*l) (by positivity) (dvd_mul_right _ _))

private theorem bound_grid (hd : (grid pool d).card ≤ b^d) (J : ℕ)
    {k : ℕ} (hk : 0 < k) (hm : 0 < m) (hdk : d ∣ k) :
    ((grid pool (J+m*k)).card:ℝ) ≤ (grid pool J).card * (b^m)^k := by
  rw [← pow_mul]
  have H := Nat.cast_le (α:=ℝ) |>.mpr (grid_mul pool_unit pool_inv J (m*k))
  rw [Nat.cast_mul] at H
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  obtain ⟨l,hl⟩ := dvd_mul_of_dvd_right hdk m
  have hl' : 0 < l := by
    by_contra! h
    rw [show l = 0 by omega,mul_zero] at hl
    exact (Nat.mul_pos hm hk).ne' hl
  rw [hl,pow_mul]
  refine (Nat.cast_le.mpr (grid_pow pool_unit pool_inv d l hl')).trans ?_
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hd l

private theorem rate_algebra {A B C P : ℝ} {k : ℕ}
    (hA : 1 ≤ A) (hB : 0 < B) (hC : 1 ≤ C)
    (h : (A^(J+m*k) / 16)^r ≤ C^r *
      (((C * (B^m)^k)^r)^(1-e) * P^k)) :
    ((A^m)^r)^k ≤ (16^r * C^r * ((C^r)^(1-e))) * ((((B^m)^r)^(1-e) * P)^k) := by
  have hC' : 0 < C := by linarith
  have hA' : 0 < A := by linarith
  have l : ((A^m)^r)^k ≤ (A^(J+m*k))^r := by
    rw [← pow_mul, Nat.mul_comm r k, pow_mul,← pow_mul A m k]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hA (by omega)) _
  refine l.trans ?_
  rw [div_pow, div_le_iff₀ (by positivity), mul_pow C,
    Real.mul_rpow (by positivity) (by positivity),← pow_mul (B^m),Nat.mul_comm k r,pow_mul,
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ (B^m)^r) k,mul_comm (k:ℝ),Real.rpow_mul_natCast (by positivity)] at h
  rw [mul_pow _ P]
  exact h.trans_eq (by ring)

theorem upper_rate (holes' : Holes J D) (hd : 1 ≤ D) (hr : r = 2^m) (hm : 0 < m)
    (he : 0 < e) (he' : e < 1/2) (hM : (D+1)^r + 1 ≤ M)
    (budget : Budget r ((2^m)^r) M e) (ha : 1 < a) (hl : Rich a pool)
    (hb : a < b) (hg : ∃ d : ℕ, 0 < d ∧ (grid pool d).card ≤ b^d) :
    (a^m)^r ≤ ((b^m)^r)^(1-e) * M^(2*e) := by
  have hp := zero_lt_one.trans ha
  have hp' := hp.trans hb
  have hM' : 0 < M := by linarith [show 0 ≤ (D+1)^r from pow_nonneg (by linarith) r]
  obtain ⟨d,hpos,hb'⟩ := hg
  obtain ⟨x,hx⟩ := first_live ha hl
  let C := ((grid pool J).card:ℝ)
  have hc : 1 ≤ C := by
    obtain ⟨y,hy⟩ := rich_ne hl pool_unit
    have hh : 1 ≤ (grid pool J).card := card_pos.mpr ⟨_,entry pool_unit hy _⟩
    unfold C
    exact_mod_cast hh
  refine compare_rates (C:=16^r * C^r * ((C^r)^(1-e))) (by positivity) ?_ hpos ?_
  · have h₁ := one_le_pow₀ (n:=r) hc
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h₁)
      (Real.one_le_rpow h₁ (by linarith))
  intro k hk hk'
  have H := (many_routes ha hx (J+m*k) r).trans
    (upper holes' hd hr he he' hM budget x k rfl)
  apply rate_algebra (J:=J) ha.le hp' hc
  refine H.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (by positivity)) (by positivity))
  exact Real.rpow_le_rpow (by positivity)
    (pow_le_pow_left₀ (by positivity) (bound_grid hb' J hk hm hk') r) (by linarith)


private theorem rate_contra (ha : 1 < a) (hm : 0 < M) (he : 0 < e)
    (hlt : M^2 < (a^m)^r)
    (h : (a^m)^r ≤ ((a^m)^r)^(1-e) * M^(2*e)) : False := by
  let A := (a^m)^r
  have hp : 0 < A := by have := zero_lt_one.trans ha; unfold A; positivity
  have hh : M^(2*e) < A^e := by
    rw [Real.rpow_mul hm.le,Real.rpow_two]
    exact Real.rpow_lt_rpow (by positivity) hlt he
  have H := h.trans_lt (mul_lt_mul_of_pos_left hh (Real.rpow_pos_of_pos hp (1-e)))
  change A < A^(1-e)*A^e at H
  rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at H
  exact lt_irrefl _ H

/-- Positive exponential growth of the admissible tails would fill
the phase set. This proof uses only finite products and compactness. -/
theorem no_rich (h : phases ≠ Set.univ) (ha : 1 < a) : ¬ Rich a pool := by
  intro h₀
  obtain ⟨b,hb,hR,hmax⟩ := maximal ha h₀
  obtain ⟨J,D,hD,hholes⟩ := holes h
  have hp : 0 < D+1 := by linarith
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((2*(D+1))^2) hb
  have hm' : 0 < m := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,pow_zero] at hm
    nlinarith)
  let r := 2^m
  have hr : 0 < r := by unfold r; positivity
  let M := (2*(D+1))^r
  have hM : (D+1)^r+1 ≤ M := by
    have hh : (2:ℝ) ≤ 2^r := by simpa using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ r from hr))
    unfold M
    rw [mul_pow]
    nlinarith [one_le_pow₀ (n:=r) (by linarith : 1 ≤ D+1)]
  have hM' : 1 ≤ M := one_le_pow₀ (by linarith)
  have hA : (1:ℝ) ≤ (2^m)^r := one_le_pow₀ (one_le_pow₀ (by norm_num))
  obtain ⟨e,he,he',hB⟩ := exists_budget r hA hM'
  apply rate_contra (m:=m) (r:=r) hb (zero_lt_one.trans_le hM') he
  · unfold M
    rw [← pow_mul,Nat.mul_comm, pow_mul]
    exact pow_lt_pow_left₀ hm (by positivity) hr.ne'
  let F : ℝ → ℝ := fun c => ((c^m)^r)^(1-e) * M^(2*e)
  have hc : Continuous F :=
    (((continuous_id.pow m).pow r).rpow_const (fun _ => Or.inr (by linarith))).mul continuous_const
  have ht : Tendsto F (𝓝[>] b) (𝓝 (F b)) := hc.continuousAt.continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with c hc'
  exact upper_rate hholes hD rfl hm' he he' hM hB hb hR hc' (hmax c hc')

end
end Knuth.Box

namespace Knuth
open Box

/-- If the phase set is proper, the allowable binary tails have
zero upper box dimension. This also applies to every subset of them. -/
theorem tails_zero (h : phases ≠ Set.univ) (a : ℝ) (ha : 1 < a) :
    ∃ d : ℕ, 0 < d ∧ 8 * ((Box.grid pool d).card:ℝ) < a^d := by
  have H := no_rich h ha
  unfold Rich at H
  push Not at H
  obtain ⟨d,hd⟩ := H
  refine ⟨d,Nat.pos_of_ne_zero ?_,hd⟩
  intro hz
  subst d
  rw [pow_zero] at hd
  obtain ⟨x,hx⟩ := phase_exists
  have hz : (0:ℝ) ∈ pool := ⟨⟨le_rfl,zero_le_one⟩,x,hx,by simpa using fun _ : ℕ => hx⟩
  have H : (0:ℝ) < (Box.grid pool 0).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,entry pool_unit hz _⟩)
  have hc : (1:ℝ) ≤ (Box.grid pool 0).card := by exact_mod_cast
    (show 1 ≤ (Box.grid pool 0).card from Nat.cast_pos.mp H)
  linarith

end Knuth
