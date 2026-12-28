import Proofs.Expressions.Real.MinimumFor91.Spacing

namespace ThreeFours.NinetyOne.Geo
open Nat hiding log log_pow
open QDomain Cancel QDomain.Growth
open Real (log log_pow log_mul)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local notation "D" => numDerangements
variable {n m k a i j d b : ℕ} {X Y R Z q : ℚ} {u r : ℝ}

theorem peak_small (x : Peak Z a n) : 1000*(a:ℝ) ≤ n := by
  have sq := log_sq x.large
  have l := log_large x.large
  nlinarith [x.small]

theorem beyond (x : Peak Z a n) (ha : Wrote a) (hb : Wrote b) (wm : Writes 1 m)
    (lt : n < m) (bm : b ≤ m) (hr : 0 < r) (s : Ratio a b r)
    (lo : 0.5*W m ≤ r*J Z) (hi : r*J Z ≤ 2.1*W m)
    (near : Paired m n → False) : False := by
  have ml := x.large.trans lt.le
  have far := (gap wm x.written ml lt).resolve_left near
  refine distant ha hb wm x.written x.large lt x.small far bm hr s ?_ ?_
  · have := mul_le_mul_of_nonneg_left (J_precise x.entry x.large).2 hr.le
    linarith [large_W ml]
  · have := mul_le_mul_of_nonneg_left (J_precise x.entry x.large).1 hr.le
    linarith [large_W ml]

theorem big_count (x : Peak Z a n) (s : Ratio a b r) (_hr : 0 < r)
    (e : n ≤ b) : 10 ≤ r := by
  have z : (n:ℝ) ≤ b := by exact_mod_cast e
  have t := large3.trans x.large
  have p := peak_small x
  have g : (1000000000:ℝ) ≤ n := by exact_mod_cast t
  by_contra! h
  nlinarith [s.1,Nat.cast_nonneg (α:=ℝ) a]

/-- At the largest input the standard bands are preserved by deleting
the target direction. Only a genuine double contribution can reach 2. -/
structure Window (m b : ℕ) (u : ℝ) : Prop where
  written : Writes 1 m
  order : b ≤ m
  upper : u ≤ 2*W m + 128
  range : A 3 ≤ m → Bands m u
  double : A 3 ≤ m → 1.9*W m ≤ u → b=m

theorem exclude_peak (x : Peak Z a n) (ha : Wrote a) (hb : Wrote b) (hd : 2 ≤ 2^k)
    (s : Ratio a b (↑(2^k:ℕ))) (w : Window m b u) (e : u = (↑(2^k:ℕ):ℝ)*J Z) : False := by
  subst u
  let d : ℝ := ↑(2^k:ℕ)
  have f : (2:ℝ) ≤ d := by unfold d; exact_mod_cast hd
  have t : 0 < d := by linarith
  obtain ⟨l,h⟩ := J_precise x.entry x.large
  have g := large_W x.large
  have lower := mul_le_mul_of_nonneg_left l t.le
  have next := mul_le_mul_of_nonneg_right f (show 0 ≤ W n by linarith)
  have lim : 1.99*W n ≤ d*J Z := by linarith
  have up : d*J Z ≤ 2*W m + 128 := w.upper
  rcases lt_trichotomy m n with sm|rfl|lt
  · have gap := digit_gap x.written w.written (by have := large3.trans x.large; omega) sm
    have le := W_scaled sm.le (by omega) (show (m:ℝ) ≤ 0.4*n by
      have g : 5*(m:ℝ) ≤ 2*n := by exact_mod_cast gap
      linarith)
    linarith
  · have e := w.double x.large (by change 1.9*W m ≤ d*J Z; linarith)
    have big := big_count x s t e.ge
    have := mul_le_mul_of_nonneg_right big (show 0 ≤ W m by linarith)
    linarith
  have f0 : Fit n (2^k) (d*J Z) := by
    have h1 := mul_le_mul_of_nonneg_left h t.le
    have h2 := mul_nonneg t.le (by linarith : 0 ≤ W n)
    constructor <;> dsimp only [d] at * <;> linarith
  have ml := x.large.trans lt.le
  have bnd : Bands m (d*J Z) := w.range ml
  have p := large_W ml
  apply beyond x ha hb w.written lt w.order t s
  · rcases bnd with h|h|h|h <;> linarith
  · rcases bnd with h|h|h|h <;> linarith
  exact fun v => no_adjacent ml v bnd f0

theorem peak_factor (x : Peak Z a n) (ha : Wrote a) (hb : Wrote b)
    (hr : 0 < r) (s : Ratio a b r) (e : J b.factorial = r*J Z) : False := by
  have u := J_precise x.entry x.large
  have f := mul_le_mul_of_nonneg_left u.1 hr.le
  have g := large_W x.large
  have e1 : Entry b (b.factorial:ℚ) := .fact hb.1 (by have := hb.2; omega)
  have h := J_upper e1 (by have := hb.2; omega)
  rcases le_or_gt b n with l|l
  · have p := peak_small x
    have hi := mul_le_mul_of_nonneg_left (Growth.log_mono (by have := hb.2; omega : 0 < b) l)
      (Nat.cast_nonneg (α:=ℝ) b)
    have v := mul_le_mul_of_nonneg_right s.1 (show 0 ≤ log n by linarith [log_large x.large])
    have y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p hr.le)
      (by linarith [log_large x.large] : 0 ≤ log n)
    have z := mul_pos hr (by linarith : 0 < W n)
    unfold W at *
    linarith
  have ml := x.large.trans l.le
  have p := large_W ml
  apply beyond x ha hb hb.1 l le_rfl hr s
  · linarith [(J_precise e1 ml).1]
  · linarith
  intro adj
  have cnt := big_count x s hr l.le
  have k := mul_le_mul_of_nonneg_right cnt (by linarith : 0 ≤ W n)
  linarith [(W_pair ml adj).1]

theorem peak_peak (x : Peak Z a n) (y : Peak X b m) (ha : Wrote a) (hb : Wrote b)
    (hr : 0 < r) (s : Ratio a b r) (e : J X = r*J Z) : X=Z := by
  have g := large_W x.large
  have t := large_W y.large
  have u := J_precise x.entry x.large
  have v := J_precise y.entry y.large
  have f := mul_le_mul_of_nonneg_left u.1 hr.le
  rcases lt_trichotomy m n with l|rfl|l
  · have sm : 20*log m ≤ 9*log n := by
      rcases gap x.written y.written x.large l with h|h
      · obtain ⟨i,hi,eq,_⟩ := h
        exact (x.odd (eq.symm ▸ Nat.dvd_factorial (by decide : 0 < 2) (by omega))).elim
      exact h
    have small := tiny_W x.large l sm
    have pos : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := hb.2; omega)
    have hi := mul_le_mul_of_nonneg_left x.small hr.le
    have p := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 3*r*log n by linarith [s.1])
      (Nat.cast_nonneg (α:=ℝ) n)
    unfold W at *
    linarith
  · rw [x.eq,y.eq]
  exact (beyond x ha hb y.written l (by
    have := peak_small y
    have : (b:ℝ) ≤ m := by linarith [Nat.cast_nonneg (α:=ℝ) b]
    exact_mod_cast this) hr s (by linarith) (by linarith) (by
      rintro ⟨i,hi,eq,_⟩
      exact y.odd (eq.symm ▸ Nat.dvd_factorial (by decide : 0 < 2) (by omega)))).elim

end
end ThreeFours.NinetyOne.Geo
