import Math.Knuth.Cover
import Proofs.Knuth.FromFour.Growth

namespace Knuth.Box
open Finset Filter
open scoped Topology
noncomputable section
open Classical

/-- A list of allowed blocks, and a starting index after which it applies. -/
abbrev Book := ℕ × ℕ × Finset ℤ

def low (a : ℝ) (f : ℝ → ℝ) (b : Book) : Set ℝ :=
  {y | (b.2.2.card : ℝ) < a^b.1 ∧ ∀ j ≥ b.2.1, cell b.1 (tail j (f y)) ∈ b.2.2}

def Expanding (f : ℝ → ℝ) :=
  (∀ y ∈ Set.Icc (0:ℝ) 1, f y ∈ Set.Icc (0:ℝ) 4) ∧
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, x-y ≤ 2*|f x-f y|

variable {S : Set ℝ} {a : ℝ} {f : ℝ → ℝ}

theorem expand_id : Expanding id := by
  refine ⟨fun _ h => ⟨h.1,by simpa using h.2.trans (by norm_num : (1:ℝ) ≤ 4)⟩,?_⟩
  intro x _ y _
  simp only [id_eq]
  linarith [le_abs_self (x-y),abs_nonneg (x-y)]

theorem expand_exp {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Expanding (fun x => exp₂ (t+x)) := by
  constructor
  · intro y hy
    refine ⟨(ep _).le,?_⟩
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show t+y ≤ (↑(2:ℕ):ℝ) by push_cast; linarith [ht.2,hy.2])
    rw [Real.rpow_natCast] at hh
    exact hh.trans (by norm_num)
  intro x _ y hy
  by_cases h : x ≤ y
  · linarith [abs_nonneg (exp₂ (t+x)-exp₂ (t+y))]
  have hh : 1/2 ≤ Real.log 2 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at H
    linarith
  have H := Real.log_le_sub_one_of_pos (ep (x-y))
  rw [exp₂,Real.log_rpow (by norm_num)] at H
  have H' : (x-y)/2 + 1 ≤ exp₂ (t+x) / exp₂ (t+y) := by
    rw [← esub,show t+x-(t+y)=x-y by ring,exp₂]
    nlinarith
  rw [le_div_iff₀ (ep _)] at H'
  have hb : 1 ≤ exp₂ (t+y) := Real.one_le_rpow (by norm_num) (add_nonneg ht.1 hy.1)
  nlinarith [le_abs_self (exp₂ (t+x)-exp₂ (t+y))]

private theorem decode (hf : Expanding f) {x y : ℝ} {n : ℕ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (he : cell n (f x) = cell n (f y)) (hm : cell n x % 4 = cell n y % 4) :
    cell n x = cell n y := by
  have h (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      (he : cell n (f x) = cell n (f y)) : cell n x < cell n y + 3 := by
    have h₁ := (hf.2 x hx y hy).trans (mul_le_mul_of_nonneg_left (close_of_cell he)
      (by norm_num))
    rw [width, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, mul_sub] at h₁
    have ht : (↑(cell n x):ℝ) < cell n y + (3:ℝ) := by
      unfold cell
      linarith [Int.floor_le ((2:ℝ)^n*x),Int.lt_floor_add_one ((2:ℝ)^n*y)]
    exact_mod_cast ht
  have := h x y hx hy he
  have := h y x hy hx he.symm
  omega

theorem grid_pullback (hs : UnitSet S) (hf : Expanding f) (n : ℕ) (W : Finset ℤ)
    (hc : ∀ x ∈ S, cell n (f x) ∈ W) : (grid S n).card ≤ W.card * 4 := by
  have h (k : ℤ) (hk : k ∈ grid S n) := (mem_grid hs).mp hk
  choose! x hx he using h
  let keys := W ×ˢ Ico (0:ℤ) 4
  have hcard : keys.card = W.card * 4 := by rw [card_product]; rfl
  rw [← hcard]
  apply card_le_card_of_injOn (fun k => (cell n (f (x k)),k%4))
  · exact fun k hk => mem_product.mpr ⟨hc _ (hx k hk),mem_Ico.mpr
      ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩⟩
  intro k hk l hl H
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj H
  rw [← he k hk,← he l hl] at h₂ ⊢
  exact decode hf (hs (hx k hk)) (hs (hx l hl)) h₁ h₂

theorem blocks (hs : UnitSet S) (hf : Expanding f) (b : Book)
    (k : ℕ) (h : ∀ x ∈ S, ∀ i < k, cell b.1 (tail (b.2.1 + b.1*i) (f x)) ∈ b.2.2) : ∃ W : Finset ℤ,
    W.card ≤ (Icc (0:ℤ) (2^b.2.1*4)).card * b.2.2.card^k ∧
    ∀ x ∈ S, cell (b.2.1 + b.1*k) (f x) ∈ W := by
  induction k with
  | zero =>
    refine ⟨Icc (0:ℤ) (2^b.2.1*4),by simp,fun x hx => ?_⟩
    rw [Nat.mul_zero,add_zero]
    have hh := hf.1 _ (hs hx)
    refine mem_Icc.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) hh.1),?_⟩
    unfold cell
    conv_rhs => rw [← Int.floor_intCast (R:=ℝ) ((2:ℤ)^b.2.1 * 4)]
    apply Int.floor_mono
    push_cast
    gcongr
    exact hh.2
  | succ k ih =>
    obtain ⟨W,hw,hc⟩ := ih (fun x hx i hi => h x hx i (by omega))
    refine ⟨joinWords W b.2.2 b.1,?_,fun x hx => ?_⟩
    · rw [pow_succ,← mul_assoc]
      exact (join_size _ _ _).trans (Nat.mul_le_mul_right _ hw)
    rw [Nat.mul_succ,← add_assoc]
    exact join_mem (hc x hx) (h x hx k (Nat.lt_succ_self _))

theorem low_cheap (ha : 1 < a) (hs : UnitSet S) (hf : Expanding f) (b : Book)
    (ε : ℝ) (he : 0 < ε) : ∃ d : ℕ, (grid (S ∩ low a f b) d).card / a^d ≤ ε := by
  let T := S ∩ low a f b
  have ht : UnitSet T := fun _ h => hs h.1
  by_cases hn : T.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have hp := zero_lt_one.trans ha
    let C : ℝ := ((Icc (0:ℤ) (2^b.2.1*4)).card:ℝ) * 4 / a^b.2.1
    have h₁ : (b.2.2.card:ℝ) / a^b.1 < 1 := (div_lt_one (by positivity)).mpr hx.2.1
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h₁).const_mul C
    rw [mul_zero] at hh
    obtain ⟨k,hk⟩ := (hh.eventually (gt_mem_nhds he)).exists
    obtain ⟨W,hw,hc⟩ := blocks ht hf b k (fun _ h i _ => h.2.2 _ (Nat.le_add_right _ _))
    refine ⟨b.2.1 + b.1*k,le_trans ?_ hk.le⟩
    unfold C
    rw [div_pow, ← pow_mul, div_mul_div_comm, ← pow_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have H := (grid_pullback ht hf _ W hc).trans (Nat.mul_le_mul_right 4 hw)
    rw [mul_right_comm _ 4]
    exact_mod_cast H
  have hT : S ∩ low a f b = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  exact ⟨0,by simp [hT,grid,he.le]⟩

/-- A countable catalogue of all short dictionaries. -/
theorem prune (ha : 1 < a) (hs : UnitSet S) (hi : Invariant S) (hk : IsCompact S)
    (hr : Rich a S) (A : Set ℝ) (hf : Expanding f)
    (h : ∀ x ∈ S, x ∉ A → ∃ b, x ∈ low a f b) :
    ∀ n : ℕ, a^n ≤ 16 * (grid (S ∩ A) n).card := by
  obtain ⟨b,hb⟩ := exists_surjective_nat Book
  apply remove_small ha hs hi hk hr A (fun i => low a f (b i)) _ (fun i => low_cheap ha hs hf _)
  intro x hx
  by_cases he : x ∈ A
  · exact Or.inl he
  obtain ⟨z,hz⟩ := h x hx he
  obtain ⟨i,rfl⟩ := hb z
  exact Or.inr ⟨i,hz⟩

end
end Knuth.Box
