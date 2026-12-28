import Math.Knuth.Charge

namespace Knuth.Code
open Finset Real
noncomputable section
open Classical

abbrev Test := ℕ → ℝ → Prop

def part (X : Finset ℝ) (f : ℝ → ℝ) (i : ℕ) (u : ℤ) :=
  X.filter fun x => cell i (f x) = u

def pop (X : Finset ℝ) (f : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  (part X f i (cell i (f x))).card

def share (X : Finset ℝ) (f : ℝ → ℝ) (i : ℕ) (x : ℝ) :=
  pop X f (i+1) x / pop X f i x

def mass (δ η : ℝ) (D : ℕ) (X : Finset ℝ) (f : ℝ → ℝ)
    (b : Test) (l m : ℕ) (x : ℝ) :=
  ∏ i ∈ Ico l m, toll δ η D (share X f i x) (b i x)

structure Reads (S : Finset ℝ) (f : ℝ → ℝ) (b : Test) (l m : ℕ) : Prop where
  start : ∀ x ∈ S, ∀ y ∈ S, cell l (f x) = cell l (f y)
  step : ∀ i, l ≤ i → i < m → ∀ x ∈ S, ∀ y ∈ S, cell i (f x) = cell i (f y) →
    ¬ b i x → ¬ b i y → cell (i+1) (f x) = cell (i+1) (f y)
  stop : ∀ x ∈ S, ∀ y ∈ S, cell m (f x) = cell m (f y) → x = y

variable {X S : Finset ℝ} {x : ℝ} {f : ℝ → ℝ} {l m D : ℕ} {b : Test} {δ η : ℝ}

theorem pop_ge (hx : x ∈ X) (f : ℝ → ℝ) (i : ℕ) : 1 ≤ pop X f i x := by
  have H : 1 ≤ (part X f i (cell i (f x))).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  unfold pop
  exact_mod_cast H

theorem pop_pos (hx : x ∈ X) (f : ℝ → ℝ) (i : ℕ) : 0 < pop X f i x :=
  zero_lt_one.trans_le (pop_ge hx f i)

theorem share_pos (hx : x ∈ X) (f : ℝ → ℝ) (i : ℕ) : 0 < share X f i x :=
  div_pos (pop_pos hx f _) (pop_pos hx f _)

theorem share_one (hx : x ∈ X) (f : ℝ → ℝ) (i : ℕ) : share X f i x ≤ 1 := by
  apply (div_le_one (pop_pos hx f i)).mpr
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,cell_mono he (by omega)⟩

theorem mass_pos (h : Tariff δ η D) (hx : x ∈ X) (f : ℝ → ℝ) (b : Test) (l m : ℕ) :
    0 < mass δ η D X f b l m x :=
  prod_pos fun i _ => h.positive (share_pos hx f i) _

/-- All inputs giving the same side information have total mass at most one. -/
theorem kraft (h : Tariff δ η D) (hS : S ⊆ X) (hl : l ≤ m)
    (hr : Reads S f b l m) : ∑ x ∈ S, mass δ η D X f b l m x ≤ 1 := by
  induction hl using Nat.decreasingInduction generalizing S with
  | self =>
    have H : S.card ≤ 1 := card_le_one.mpr (fun x hx y hy => hr.stop x hx y hy (hr.start x hx y hy))
    simpa [mass] using (show (S.card:ℝ) ≤ 1 by exact_mod_cast H)
  | of_succ i hi ih =>
    by_cases hn : S.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp hn]
    obtain ⟨z,hz⟩ := hn
    let g (x : ℝ) := cell (i+1) (f x)
    let T := S.image g
    let w (u : ℤ) : ℝ := (part X f (i+1) u).card / pop X f i z
    let B (u : ℤ) := ∀ x ∈ S, g x = u → b i x
    have wp (u : ℤ) (_ : u ∈ T) : 0 ≤ w u :=
      div_nonneg (by positivity) (pop_pos (hS hz) f _).le
    have ws : ∑ u ∈ T, w u ≤ 1 := by
      unfold w part
      rw [← sum_div,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
      apply (div_le_one (pop_pos (hS hz) f i)).mpr
      apply Nat.cast_le.mpr
      apply card_le_card
      intro x hx
      obtain ⟨hx,hu⟩ := mem_filter.mp hx
      obtain ⟨y,hy,he⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨hx,(cell_mono he.symm (Nat.le_succ i)).trans (hr.start y hy z hz)⟩
    have uniq (u : ℤ) (_ : u ∈ T) (v : ℤ) (_ : v ∈ T) (hu : ¬B u) (hv : ¬B v) :
        u = v := by
      unfold B at hu hv
      push Not at hu hv
      obtain ⟨x,hx,rfl,hx'⟩ := hu
      obtain ⟨y,hy,rfl,hy'⟩ := hv
      exact hr.step i le_rfl hi x hx y hy (hr.start _ hx _ hy) hx' hy'
    rw [← sum_fiberwise_of_maps_to (g:=g) (t:=T) (fun x hx => mem_image_of_mem g hx)]
    refine (sum_le_sum ?_).trans (h.total T w B wp ws uniq)
    intro u hu
    let V := S.filter fun x => g x = u
    have hv : V ⊆ S := filter_subset _ _
    have hv' := hv.trans hS
    have hR : Reads V f b (i+1) m := by
      refine ⟨fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm,
        fun j hj hj' x hx y hy => hr.step j (by omega) hj' x (hv hx) y (hv hy),
        fun x hx y hy => hr.stop x (hv hx) y (hv hy)⟩
    have pos : 0 ≤ toll δ η D (w u) (B u) := by
      have := wp u hu
      unfold toll
      split <;> positivity
    have H (x : ℝ) (hx : x ∈ V) :
        mass δ η D X f b i m x ≤ toll δ η D (w u) (B u) * mass δ η D X f b (i+1) m x := by
      have eq : share X f i x = w u := by
        have hg : cell (i+1) (f x) = u := (mem_filter.mp hx).2
        unfold share w pop
        rw [hg,hr.start _ (hv hx) _ hz]
      unfold mass
      rw [prod_eq_prod_Ico_succ_bot hi, eq]
      apply mul_le_mul_of_nonneg_right _ (mass_pos h (hv' hx) _ _ _ _).le
      by_cases hB : B u
      · simp only [toll,hB _ (hv hx) (mem_filter.mp hx).2,hB,↓reduceIte,le_refl]
      conv_rhs => rw [toll,ite_eq_right hB]
      exact h.top (wp _ hu) (eq ▸ share_one (hv' hx) f i) _
    refine (sum_le_sum H).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right pos (ih hv' hR)

end
end Knuth.Code
