import Proofs.Expressions.Real.MinimumFor91.SmallSeeds

namespace ThreeFours.NinetyOne.Geo
open Nat hiding log log_pow
open QDomain Cancel QDomain.Growth
open Real (log log_pow)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {n m k a i j d b : ℕ} {X Y R Z q : ℚ} {u : ℝ}

theorem bottom (x : Entry n X) : -100 ≤ J X := by
  have g := (J_est x).1
  by_cases sm : n < 16
  · have m : (n:ℝ) ≤ 16 := by exact_mod_cast sm.le
    have := W_mono (Nat.zero_le n)
    norm_num [W] at this
    unfold W at g
    linarith
  have h := Growth.log_mono (by decide : 0 < 2^4) (by omega : 2^4 ≤ n)
  rw [Nat.cast_pow,log_pow] at h; norm_num at h
  have l : 2 ≤ log n := by linarith [Growth.log_two.1]
  unfold W at g
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem spreadJ (x : Entry m X) (y : Entry n Y) (l : n < m) (t : D 24 ≤ m) :
    0.55 * W m ≤ J X - J Y ∧ 0 < W m := by
  have big := (show 10000 ≤ D 24 by decide).trans t
  have g := (x.big (by omega)).2.1
  have p := mul_le_mul_of_nonneg_left (log24 t) (Nat.cast_nonneg (α:=ℝ) m)
  have f : (10000:ℝ) ≤ m := by exact_mod_cast big
  have b : W n ≤ 0.4*W m := by
    apply W_scaled l.le (by omega)
    rcases Nat.eq_zero_or_pos n with rfl|u
    · simp; positivity
    have h : 5*(n:ℝ) ≤ 2*m := by exact_mod_cast digit_gap g (y.big u).2.1 (by omega) l
    linarith
  have z : 50*(m:ℝ) ≤ W m := by rw [mul_comm]; exact p
  constructor <;> linarith [(J_est x).1,(J_est y).2]

theorem different_bands (x : Entry m X) (y : Entry n Y) (l : n < m) (t : A 3 ≤ m)
    (e : u = J X + J Y ∨ u = J X - J Y) : Bands m u ∧ u < 1.9 * W m := by
  have h := J_precise x t
  have g := large_W t
  have big := large3.trans t
  have side : (-0.001*W m ≤ J Y ∧ J Y ≤ 0.001*W m) ∨
      (0.35*W m ≤ J Y ∧ J Y ≤ 0.39*W m) := by
    by_cases sm : n=0
    · subst n
      have z := (J_est y).2
      norm_num [W] at z
      exact .inl ⟨by linarith [bottom y],by linarith⟩
    rcases gap (x.big (by omega)).2.1 (y.big (by omega)).2.1 t l with p|p
    · have r := W_pair t p
      have w : (n:ℝ) ≤ m := by exact_mod_cast l.le
      exact .inr ⟨by linarith [(J_est y).1,W_big t],by linarith [(J_est y).2]⟩
    have z := tiny_W t l p
    exact .inl ⟨by linarith [bottom y],by linarith [(J_est y).2,W_big t]⟩
  rcases side with h'|h' <;> rcases e with e|e
  · exact ⟨.inr (.inl ⟨by linarith,by linarith⟩),by linarith⟩
  · exact ⟨.inr (.inl ⟨by linarith,by linarith⟩),by linarith⟩
  · exact ⟨.inr (.inr (.inl ⟨by linarith,by linarith⟩)),by linarith⟩
  · exact ⟨.inl ⟨by linarith,by linarith⟩,by linarith⟩

theorem window_diff (x : Entry m X) (y : Entry n Y) (l : n < m) (bm : b ≤ m)
    (e : u = J X + J Y ∨ u = J X - J Y) : Window m b u := by
  refine ⟨(x.big (by omega)).2.1,bm,?_,fun a => (different_bands x y l a e).1,?_⟩
  · have a := (J_est x).2
    have g := (J_est y).2
    have := W_mono l.le
    have t : 0 ≤ W m := mul_nonneg (Nat.cast_nonneg _) (Growth.log_nat (by omega))
    rcases e with e|e <;> linarith [bottom y]
  · exact fun a g => ((different_bands x y l a e).2.not_ge g).elim

theorem window_same (x : Entry m X) (y : Entry m Y) (w : Writes 1 m) :
    Window m m (J X+J Y) := by
  refine ⟨w,le_rfl,by linarith [(J_est x).2,(J_est y).2],?_,fun _ _ => rfl⟩
  intro t
  have h := J_precise x t
  have g := J_precise y t
  have := large_W t
  exact .inr (.inr (.inr ⟨by linarith,by linarith⟩))

theorem fact_der_neg (x : Wrote b) : J b.factorial < J (D b) := by
  have vb := v_bounds 7 b (by decide)
  have big := x.2
  have w : 0 < D b := by have := der_gt (m:=1) (n:=b) (by omega) (by omega); omega
  have l := d7bound (show 6 ≤ b by omega)
  have strict : padicValRat 7 (D b:ℚ) < v 7 b := by
    have better : 12*padicValNat 7 (D b) ≤ b := by
      by_cases d : 7 ∣ D b
      · rw [Ratio.seven (by omega) d]
        have f (i : ℕ) (g : 2 ≤ i) : 12*i ≤ 7^i := by
          induction i,g using Nat.le_induction with
          | base => decide
          | succ i g ih => rw [pow_succ]; omega
        by_cases small : padicValNat 7 (b-1) < 2
        · omega
        exact (f _ (by omega)).trans ((Nat.le_of_dvd (by omega : 0 < b-1)
          pow_padicValNat_dvd).trans (by omega))
      rw [padicValNat.eq_zero_of_not_dvd d]; omega
    rw [padicValRat.of_nat]; omega
  have h : len b.factorial ≤ len (3*(D b:ℚ)) :=
    len_mono (by positivity) (by exact_mod_cast (der_bounds (show 3 ≤ b by omega)).1)
  rw [len_mul (by norm_num) (by positivity)] at h
  have z : len 3 ≤ 2 := by norm_num [len]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have g : (padicValRat 7 (D b:ℚ):ℝ) + 1 ≤ padicValRat 7 (b.factorial:ℚ) := by
    have temp := (show padicValRat 7 (D b:ℚ) + 1 ≤ v 7 b by omega)
    unfold v at temp
    exact_mod_cast temp
  have r := mul_le_mul_of_nonneg_right g (by linarith [lambda.1] : 0 ≤ log 91)
  unfold J
  linarith [lambda.1]

def Source (X : ℚ) (b m : ℕ) := (b=m ∧ X=b.factorial) ∨ Peak X b m

theorem Source.entry (x : Source X b m) (hb : Wrote b) : Entry m X := by
  rcases x with ⟨rfl,rfl⟩|t
  · exact .fact hb.1 (by have := hb.2; omega)
  exact t.entry

theorem Source.le (x : Source X b m) : b ≤ m := by
  rcases x with ⟨rfl,_⟩|t
  · exact le_rfl
  have := peak_small t
  exact_mod_cast (show (b:ℝ) ≤ m by linarith [Nat.cast_nonneg (α:=ℝ) b])

theorem Source.same (u : Source X b m) (x : Ray X b i) (y : Entry m Y) (ne : X≠Y)
    (l : p Y ≤ p X) : b=m ∧ J X < J Y := by
  have g := u.le; have := x.base.2
  rcases u with ⟨rfl,rfl⟩|t
  · rcases (y.big (by omega)).2.2.1 with f|rfl
    · exact (ne f.symm).elim
    exact ⟨rfl,fact_der_neg x.base⟩
  rcases (y.big (by omega)).2.2.1 with rfl|e
  · have h : b < m := by
      have := peak_small t
      have r : (b:ℝ) < m := by linarith [show (265:ℝ) ≤ b by exact_mod_cast x.base.2]
      exact_mod_cast r
    have z := seed_gap x.base.1 t.written x.base.2 h
    have v := (show Ray m.factorial m 0 from ⟨⟨t.written,by omega⟩,rfl⟩).values.1
    rw [x.values.1,v] at l; omega
  exact (ne (t.eq.trans e.symm)).elim

end ThreeFours.NinetyOne.Geo
