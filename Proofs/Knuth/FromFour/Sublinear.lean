import Proofs.Knuth.FromFour.Middle

/-! The subexponential input to finite precision compression. -/
namespace Knuth.Box
open Finset Filter
noncomputable section
open Classical

private theorem leftover {S : Set ℝ} (hs : UnitSet S) (p l : ℕ) :
    (grid S (p+l)).card ≤ (grid S p).card * (2^l+1) := by
  let T := Set.Icc (0:ℝ) 1
  refine (card_le_card ?_).trans ((join_size (grid S p) (grid T l) l).trans
    (Nat.mul_le_mul_left _ (grid_bound _ _)))
  intro u hu
  obtain ⟨x,hx,rfl⟩ := (mem_grid hs).mp hu
  exact join_mem (entry hs hx _) (entry (S:=T) (fun _ h => h) (tail_unit _ _) _)

theorem subexp (h : phases ≠ Set.univ) {a : ℝ} (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ((grid (witnesses n) n).card:ℝ) ≤ C*a^n := by
  have hp := zero_lt_one.trans ha
  obtain ⟨d,hd,h₀⟩ := tails_zero h a ha
  obtain ⟨J,hJ⟩ := middle_words d
  let A := expand (grid pool d)
  let B := Icc (0:ℤ) (2^J*4)
  have hc : (A.card:ℝ) ≤ a^d := by
    have H : (A.card:ℝ) ≤ (grid pool d).card * (3:ℝ) := by exact_mod_cast expand_size _
    linarith
  let C := (B.card+1:ℝ)*4*(2^(J+d)+1)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*J)] with n hn
  let k := (n-2*J)/d
  let l := n-(J+d*k)
  have hk : d*k ≤ n-2*J := Nat.mul_div_le _ _
  have hl : l ≤ J+d := by
    have he : (n-2*J)%d + d*k = n-2*J := Nat.mod_add_div _ _
    have := Nat.mod_lt (n-2*J) hd
    unfold l
    omega
  have he : J+d*k+l = n := by unfold l; omega
  let book : Book := (d,J,A)
  have hblock (x : ℝ) (hx : x ∈ witnesses n) (i : ℕ) (hi : i < k) :
      cell d (tail (J+d*i) (exp₂ (0+x))) ∈ A := by
    rw [zero_add]
    have := Nat.mul_le_mul_left d hi.le
    exact hJ _ (by omega) _ (witness_mono (by omega) hx)
  obtain ⟨W,hw,hW⟩ := blocks (witness_unit n) (expand_exp (Set.left_mem_Icc.mpr zero_le_one))
    book k hblock
  have ht := (grid_pullback (witness_unit n) (expand_exp (Set.left_mem_Icc.mpr zero_le_one))
      (J+d*k) W hW).trans (Nat.mul_le_mul_right 4 hw)
  change (grid (witnesses n) (J+d*k)).card ≤ B.card*A.card^k*4 at ht
  have hh := leftover (witness_unit n) (J+d*k) l
  rw [he] at hh
  have H := Nat.cast_le (α:=ℝ) |>.mpr (hh.trans (Nat.mul_le_mul ht
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) hl) 1)))
  push_cast at H
  refine H.trans ?_
  have hpow : (A.card:ℝ)^k ≤ a^n :=
    (pow_le_pow_left₀ (by positivity) hc k).trans (by
      rw [← pow_mul]
      exact pow_le_pow_right₀ ha.le (by omega))
  unfold C
  calc
    _ ≤ ((B.card:ℝ)+1)*a^n*4*(2^(J+d)+1) := by gcongr; linarith
    _ = _ := by ring

/-- All sufficiently long prefixes of finite reachable witnesses have
arbitrarily small exponential growth rate. -/
def Sublinear : Prop := ∀ a : ℝ, 1 < a →
  ∀ᶠ n in atTop, ((grid (witnesses n) n).card:ℝ) ≤ a^n

theorem finite_sublinear (h : phases ≠ Set.univ) : Sublinear := by
  intro a ha
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have hp := zero_lt_one.trans hb
  obtain ⟨C,_,hc⟩ := subexp h hb
  have hlim := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hp).mpr hb')
  filter_upwards [hc,hlim.eventually (eventually_ge_atTop C)] with n hn hn'
  rw [div_pow,le_div_iff₀ (by positivity)] at hn'
  exact hn.trans hn'

end
end Knuth.Box
