import Math.Knuth.Decoder

/-! Average over the possible numbers of roots. We prove one bound for
each input and another for each root count, then interchange finite sums. -/
namespace Knuth.Code
open Finset Real
noncomputable section
open Classical

variable {X : Finset ℝ} {x : ℝ} {f : ℝ → ℝ} {l m D w : ℕ} {b : ℕ → Test} {δ η E C : ℝ}

theorem log_cost (h : Tariff δ η D) (hx : x ∈ X) (hl : l ≤ m)
    (herr : ∀ i ∈ Ico l m, (((range w).filter fun k => b k i x).card:ℝ) ≤ E)
    (hE : 0 ≤ E) (he : E*D ≤ w*δ) (he' : m*E*η ≤ w*δ*log X.card) :
    -(3*w*δ*log X.card) ≤ ∑ k ∈ range w, log (mass δ η D X f (b k) l m x) := by
  let L (i : ℕ) := log (share X f i x)
  have hn (i) : L i ≤ 0 := log_nonpos (share_pos hx f i).le (share_one hx f i)
  have hd := h.hd
  have hp := h.he
  have h1 (i) (hi : i ∈ Ico l m) :
      2*w*δ*L i - E*η ≤ ∑ k ∈ range w, log (toll δ η D (share X f i x) (b k i x)) := by
    have H (k : ℕ) (_ : k ∈ range w) :
        δ*L i + (if b k i x then (D:ℝ)*L i - η else 0) ≤
          log (toll δ η D (share X f i x) (b k i x)) := by
      have hh := share_pos hx f i
      unfold toll
      split
      · rw [log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow]
        have hl' : δ*L i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le (hn i)
        unfold L at *
        linarith
      rw [log_rpow hh,add_zero]
    refine le_trans ?_ (sum_le_sum H)
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
    have hneg : D*L i - η ≤ 0 := sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hn i)).trans hp.le)
    linarith [mul_le_mul_of_nonpos_right (herr i hi) hneg,mul_le_mul_of_nonpos_right he (hn i)]
  have eq (k : ℕ) : log (mass δ η D X f (b k) l m x) =
      ∑ i ∈ Ico l m, log (toll δ η D (share X f i x) (b k i x)) :=
    log_prod (fun i _ => (h.positive (share_pos hx f i) _).ne')
  simp_rw [eq]
  rw [sum_comm]
  apply le_trans _ (sum_le_sum h1)
  have hL : -log X.card ≤ ∑ i ∈ Ico l m, L i := by
    have eqL (i : ℕ) : L i = log (pop X f (i+1) x) - log (pop X f i x) :=
      log_div (pop_pos hx f _).ne' (pop_pos hx f _).ne'
    simp_rw [eqL]
    rw [sum_Ico_sub (fun i => log (pop X f i x)) hl]
    have hle : pop X f l x ≤ X.card := Nat.cast_le.mpr (card_filter_le _ _)
    linarith [log_nonneg (pop_ge hx f m),log_le_log (pop_pos hx f l) hle]
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ico]
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le m l)
  linarith [mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2*w*δ),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ E*η by positivity)]

private theorem log_total (X : Finset ℝ) (q : ℝ → ℝ) (hx : X.Nonempty)
    (hp : ∀ x ∈ X, 0 < q x) (hs : ∑ x ∈ X, q x ≤ C) (hc : 0 < C) :
    ∑ x ∈ X, log (q x) ≤ X.card * (log C - log X.card) := by
  have hx' : (0:ℝ) < X.card := Nat.cast_pos.mpr (card_pos.mpr hx)
  let a := C / X.card
  have ha : 0 < a := by unfold a; positivity
  have h (x) (hx : x ∈ X) : log (q x) ≤ log a + q x / a - 1 := by
    have H := log_le_sub_one_of_pos (div_pos (hp x hx) ha)
    rw [log_div (hp x hx).ne' ha.ne'] at H
    linarith
  refine (sum_le_sum h).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,← sum_div,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hh : (∑ x ∈ X, q x)/a ≤ X.card := by
    rw [div_le_iff₀ ha,show (X.card:ℝ)*a = C by unfold a; field_simp]
    exact hs
  rw [show log a = log C - log X.card from log_div hc.ne' hx'.ne']
  linarith

theorem compression {α : Type} [DecidableEq α] (h : Tariff δ η D)
    (hx : X.Nonempty) (hl : l ≤ m) (hw : 0 < w)
    (herr : ∀ x ∈ X, ∀ i ∈ Ico l m, (((range w).filter fun k => b k i x).card:ℝ) ≤ E)
    (hE : 0 ≤ E) (he : E*D ≤ w*δ) (he' : m*E*η ≤ w*δ*log X.card)
    (hc : 0 < C) (g : ℕ → ℝ → α)
    (bound : ∀ k ∈ range w, ((X.image (g k)).card:ℝ) ≤ C)
    (dec : ∀ k ∈ range w, ∀ u ∈ X.image (g k),
      Reads (X.filter fun x => g k x = u) f (b k) l m) :
    (1-3*δ)*log X.card ≤ log C := by
  let Q (k : ℕ) := mass δ η D X f (b k) l m
  have H (k : ℕ) (hk : k ∈ range w) : ∑ x ∈ X, Q k x ≤ C := by
    rw [← sum_fiberwise_of_maps_to (g:=g k) (t:=X.image (g k))
      (fun x hx => mem_image_of_mem _ hx)]
    apply le_trans (sum_le_sum (fun u hu => kraft h (filter_subset _ _) hl (dec k hk u hu)))
    simpa using bound k hk
  have U := sum_le_sum (fun k hk =>
    log_total X (Q k) hx (fun x hv => mass_pos h hv _ _ _ _) (H k hk) hc)
  have L := sum_le_sum (s:=X) (fun x hx => log_cost (f:=f) h hx hl (herr x hx) hE he he')
  rw [sum_comm,sum_const,card_range,nsmul_eq_mul] at U
  rw [sum_const,nsmul_eq_mul] at L
  have H' := L.trans U
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (card_pos.mpr hx)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < w*X.card by positivity)
  linarith

end
end Knuth.Code
