import Proofs.Knuth.FromFour.Statement
import Proofs.Knuth.FromFour.Records

/-! Quantitative prefix compression and Knuth's one-four conjecture. -/
namespace Knuth.Code
open Box Real Filter
noncomputable section

private theorem rate (hs : Sublinear) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, load n ≤ (n:ℝ)*ε := by
  filter_upwards [hs (exp ε) (one_lt_exp_iff.mpr he)] with n hn
  have hp := prefixes_pos n
  have h := log_le_log (by positivity : 0 < (prefixes n:ℝ)) hn
  rw [log_pow,log_exp] at h
  exact h

private theorem quantitative_aux (hs : Sublinear) (L : ℕ)
    (hL : 12 ≤ L) (hL' : 2*10000^64 ≤ L) : SmallPrefixes := by
  by_contra hbad
  obtain ⟨a,H,hH,g⟩ := guard_exists hs
  have hLp : 0 < L := by omega
  have hf : 0 < factor H := by
    unfold factor
    have : 0 < H := by omega
    positivity
  let δ : ℝ := 1/10000
  have hd : 0 < δ := by norm_num [δ]
  let η := δ/(2*L*factor H)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨D,h⟩ := tariff_exists hd (by norm_num [δ]) he
  let C := factor H * D
  have hp : 0 < D := h.pos
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rate hs (by positivity : 0 < δ/(2*L*C)))
  obtain ⟨m,hm,_,hb,hT,hl,hr⟩ := record hbad (max N (H*L)) (10000*log (overhead H))
  let w := m/L
  have hw : H ≤ w := (Nat.le_div_iff_mul_le hLp).mpr ((le_max_right _ _).trans hm)
  have hwpos : 0 < w := by omega
  have hwl : w*L ≤ m := Nat.div_mul_le_self m L
  have hw₁ : 12*w ≤ m := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hL).trans hwl
  have hw₂ : 2*w*10000^64 ≤ m := by
    rw [show 2*w*10000^64 = w*(2*10000^64) by ring]
    exact (Nat.mul_le_mul_left _ hL').trans hwl
  have hmw : (m:ℝ) ≤ 2*L*w := by
    have hu : m ≤ 2*L*w := by
      rw [mul_assoc]
      have hsum : m%L + L*w = m := Nat.mod_add_div m L
      have := Nat.mod_lt m hLp
      have := Nat.le_mul_of_pos_right L hwpos
      omega
    exact_mod_cast hu
  have h₁ : factor H * load m * D ≤ (w:ℝ)*δ := calc
    _ = load m * C := by unfold C; ring
    _ ≤ (2*L*w * (δ/(2*L*C))) * C := by
      apply mul_le_mul_of_nonneg_right _ hc.le
      exact (hN m ((le_max_left _ _).trans hm)).trans
        (mul_le_mul_of_nonneg_right hmw (by positivity))
    _ = _ := by field_simp
  have h₂ : (m:ℝ)*(factor H * load m)*η ≤ (w:ℝ)*δ*load m := calc
    _ ≤ (2*L*w)*(factor H * load m)*η :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmw
        (mul_nonneg hf.le (load_nonneg _))) he.le
    _ = _ := by unfold η; field_simp
  obtain ⟨hu,hv⟩ := shorter (by omega : 12 ≤ m) hwpos hw₂ hr
  have hsh := shrink g hH hw hw₁ hb hl h h₁ h₂
  unfold δ at hsh
  linarith only [hsh,hu,hv,hT,hb]

/-- Subexponential counts for the finite factorial witnesses force
the quantitative prefix estimate, by compression at record depths. -/
theorem quantitative (hs : Sublinear) : SmallPrefixes :=
  quantitative_aux hs (2*10000^64) (by norm_num) le_rfl

end
end Knuth.Code

namespace Knuth

theorem phases_full : phases = Set.univ := by
  by_contra h
  exact Box.no_small_prefixes (Code.quantitative (Box.finite_sublinear h))

end Knuth

namespace OMA.S_oeis_a242465

/-- Knuth's conjecture. Every positive integer can be written using one 4,
square roots, floors and factorials of natural numbers. -/
theorem main : ∀ n : ℕ, 0 < n → Reachable (n : ℝ) :=
  Knuth.one_four_of_compression Knuth.Code.quantitative

end OMA.S_oeis_a242465

namespace Knuth

/-- The version using factorial and integer square root alone. -/
theorem integer_universal (n : ℕ) (hn : 0 < n) : IntegerReachable n :=
  (integer_iff n).mpr (OMA.S_oeis_a242465.main n hn)

end Knuth

namespace Proofs.Knuth.FromFour

theorem proof : Statement :=
  ⟨OMA.S_oeis_a242465.main, Knuth.integer_universal⟩

end Proofs.Knuth.FromFour

/-- Every positive integer is reachable from a single 4 under the real rules. -/
alias Knuth.reachable_from_four := OMA.S_oeis_a242465.main
