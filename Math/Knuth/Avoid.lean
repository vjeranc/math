import Mathlib.Data.Fintype.EquivFin
import Math.Knuth.Scales
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
Select branches with no simultaneous exceptional positions. The choices
at time t can depend on the whole past. For any proposed orbit and past
the union of the forbidden shifts occupies at most half the test interval.
-/
namespace Knuth
open Finset
noncomputable section
open Classical

abbrev Dictionaries := ℕ → Finset ℝ

def light (W : Dictionaries) (k : ℕ) := (W k).card ≤ 2^size k

def errorAt (W : Dictionaries) (k i : ℕ) :=
  Bad (W k) (depth k) (size k) i

def errors (W : Dictionaries) (k : ℕ) (x : ℝ) :=
  (range (depth (k+1))).filter fun j => errorAt W k (depth k+j) x

def hits (W : Dictionaries) (k L j : ℕ) (x : ℝ) :=
  (range L).filter fun a => errorAt W k (depth k+j+a) x

def forbidden (W : Dictionaries) (k L : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  (range (block k)).biUnion fun t =>
    (errors W k (f t)).biUnion fun j => hits W k L j x

variable {W : Dictionaries} {k L l K d : ℕ}

private theorem few_errors (hw : light W k) (x : ℝ) :
    (errors W k x).card ≤ 514*(size k)^2 := by
  refine Nat.le_of_mul_le_mul_right (le_trans
    (count_bad hw (size k) (depth k) le_rfl (depth (k+1)) x) ?_) (depth_pos k)
  rw [depth_succ]
  exact le_of_eq (by ring)

private theorem few_hits (hw : light W k) (hL : depth k ≤ L) (j : ℕ) (x : ℝ) :
    (hits W k L j x).card * depth k ≤ 4*L*(size k)^2 := by
  refine le_trans (count_bad hw (size k) (depth k) (Nat.le_add_right _ j) L x) ?_
  calc
    _ ≤ 2*((L+L)*(size k*size k)) := by gcongr
    _ = _ := by ring

private theorem scale_budget {s : Finset ℕ} {a M : ℕ} {f : ℕ → Finset ℕ}
    (h : ∀ t ∈ s, (f t).card*a ≤ M) :
    (s.biUnion f).card*a ≤ s.card*M := by
  refine le_trans (Nat.mul_le_mul_right _ card_biUnion_le) ?_
  rw [sum_mul]
  exact (sum_le_sum h).trans_eq (by simp)

theorem few_forbidden (hw : light W k) (hl : Large d k) (hL : depth k ≤ L)
    (f : ℕ → ℝ) (x : ℝ) : (forbidden W k L f x).card * size k ≤ L := by
  have H : (forbidden W k L f x).card * depth k ≤
      (block k)*(514*(size k)^2 * (4*L*(size k)^2)) := by
    conv_rhs => lhs; rw [← card_range (block k)]
    apply scale_budget
    intro t _
    exact (scale_budget (fun j _ => few_hits hw hL j x)).trans
      (Nat.mul_le_mul_right _ (few_errors hw (f t)))
  apply Nat.le_of_mul_le_mul_right _ (depth_pos k)
  calc
    _ = (forbidden W k L f x).card * depth k * size k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ H
    _ = 2056 * (L * size k ^ 7) := by unfold block; ring
    _ ≤ size k * (L * size k ^ 7) :=
      Nat.mul_le_mul_right _ (le_trans (by decide : 2056 ≤ 8192) hl.1)
    _ = L * depth k := by unfold depth; ring

def excluded (W : Dictionaries) (l K L : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  (Ico l K).biUnion fun k => forbidden W k L f x

theorem few_excluded (hl : Large d l) (hL : depth K ≤ L)
    (hw : ∀ k, l ≤ k → k < K → light W k) (f : ℕ → ℝ) (x : ℝ) :
    (excluded W l K L f x).card * size l ≤ 2*L := by
  suffices H : ∀ t a, l ≤ a → K ≤ a + t →
      (excluded W a K L f x).card * size a ≤ 2*L from H K l le_rfl (by omega)
  intro t
  induction t with
  | zero =>
    intro a ha h
    simp [excluded, Ico_eq_empty_of_le (by omega : K ≤ a)]
  | succ t ih =>
    intro a ha he
    by_cases h : a < K
    swap
    · simp [excluded, Ico_eq_empty_of_le (by omega : K ≤ a)]
    have sub : excluded W a K L f x ⊆ forbidden W a L f x ∪ excluded W (a+1) K L f x := by
      intro q hq
      obtain ⟨k,hk,hq⟩ := mem_biUnion.mp hq
      have hh := mem_Ico.mp hk
      by_cases he : k = a
      · subst k; exact mem_union_left _ hq
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_Ico.mpr (by omega),hq⟩)
    have h₁ := few_forbidden (hw a ha h) (hl.mono ha)
      ((depth_mono h.le).trans hL) f x
    have h₂ := ih (a+1) (by omega) (by omega)
    rw [size_succ] at h₂
    have he := Nat.mul_le_mul_right (size a) ((card_le_card sub).trans (card_union_le _ _))
    rw [add_mul] at he
    rw [← mul_assoc, mul_comm _ 2, mul_assoc] at h₂
    omega



def Separated (E : Set ℝ) (A m : ℕ) : Prop :=
  ∀ x ∈ E, ∀ i < A, ∀ j < A, cell m (tail i x) = cell m (tail j x) → i = j

def Available (P : Set Point) (E : Set ℝ) (c : ℝ) : Prop :=
  ∀ p ∈ P, ∃ x ∈ E, ∀ a, move c p (tail a x) ∈ P

def Compatible (W : Dictionaries) (l K : ℕ) (f : ℕ → ℝ) (y : ℝ) : Prop :=
  ∀ k, l ≤ k → k < K → ∀ i, depth k ≤ i → i < depth (k+1) →
    ∀ t < block k, errorAt W k i (f t) → ¬errorAt W k i y

theorem unused {f : ℕ → ℝ} {a : ℕ} {x : ℝ} (ha : a < L)
    (he : a ∉ excluded W l K L f x) : Compatible W l K f (tail a x) := by
  intro k hk hk' i hi hi' t ht hf hy
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  apply he
  refine mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨hk,hk'⟩,mem_biUnion.mpr
    ⟨t,mem_range.mpr ht,mem_biUnion.mpr ⟨j,mem_filter.mpr
      ⟨mem_range.mpr (by omega),hf⟩,mem_filter.mpr ⟨mem_range.mpr ha,?_⟩⟩⟩⟩
  unfold errorAt Bad at hy ⊢
  rw [score_tail _ _ _ hi] at hy
  exact hy

variable {E : Set ℝ} {P : Set Point} {c : ℝ} {M : ℕ}

/-- A test interval of length J * (2M) contains at least M different
prefixes among any half of its shifts. -/
theorem many_labels (inv : Invariant E) {m J : ℕ} (hj : 0 < J)
    (sep : Separated E (2*M) m) {x : ℝ} (hx : x ∈ E) (hm : 0 < M)
    (s : Finset ℕ) (hs : s ⊆ range (J*(2*M))) (hc : J*M ≤ s.card) :
    M ≤ (s.image fun a => cell m (tail a x)).card := by
  let key := fun a => cell m (tail a x)
  have he : s.card ≤ ((range J) ×ˢ (s.image key)).card := by
    apply card_le_card_of_injOn (fun a => (a/(2*M),key a))
    · intro a ha
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2*M)).mpr
        (mem_range.mp (hs ha))),mem_image_of_mem key ha⟩
    · intro u _ v _ h
      have hh : u/(2*M) = v/(2*M) := congrArg Prod.fst h
      have hh' : key u = key v := congrArg Prod.snd h
      have hp : 0 < 2*M := by omega
      have hr := sep _ (inv _ hx (2*M*(u/(2*M)))) _ (Nat.mod_lt u hp) _ (Nat.mod_lt v hp)
      rw [tail_add,tail_add, Nat.add_comm _ (u%(2*M)), Nat.mod_add_div,
        hh, Nat.add_comm _ (v%(2*M)), Nat.mod_add_div] at hr
      have he := hr hh'
      calc
        u = _ := (Nat.mod_add_div u (2*M)).symm
        _ = v := by rw [he, hh, Nat.mod_add_div]
  rw [card_product, card_range] at he
  exact Nat.le_of_mul_le_mul_left (hc.trans he) hj

theorem choices (inv : Invariant E) (av : Available P E c) (hl : Large d l)
    (hw : ∀ k, l ≤ k → k < K → light W k)
    (hm : 0 < M) (sep : Separated E (2*M) (depth K))
    {p : Point} (hp : p ∈ P) (f : ℕ → ℝ) :
    ∃ g : Fin M → ℝ, Function.Injective (fun a => cell (depth K) (g a)) ∧
      ∀ a, g a ∈ E ∧ move c p (g a) ∈ P ∧ Compatible W l K f (g a) := by
  obtain ⟨x,hx,hmove⟩ := av _ hp
  let J := depth K
  let R := J*(2*M)
  let Z := excluded W l K R f x
  let s := range R \ Z
  let key := fun a => cell (depth K) (tail a x)
  have hL : depth K ≤ R := Nat.le_mul_of_pos_right _ (by omega)
  have hZ : Z.card * size l ≤ 2*R := few_excluded hl hL hw f x
  have hZ' := (Nat.mul_le_mul_left Z.card ((show 4 ≤ 8192 by decide).trans hl.1)).trans hZ
  have hs : J*M ≤ s.card := by
    have H := le_card_sdiff Z (range R)
    rw [card_range] at H
    have eq : R = 2*(J*M) := by unfold R; ring
    unfold s
    omega
  have hcard : Fintype.card (Fin M) ≤ Fintype.card ↥(s.image key) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact many_labels inv (depth_pos K) sep hx hm s sdiff_subset hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hrep (a : Fin M) := mem_image.mp (e a).property
  choose j hj he using hrep
  refine ⟨fun a => tail (j a) x,?_,fun a => ⟨inv _ hx _,hmove _,?_⟩⟩
  · intro a b hab
    apply e.injective
    apply Subtype.ext
    rw [← he, ← he]
    exact hab
  · exact unused (mem_range.mp (mem_sdiff.mp (hj a)).1) (mem_sdiff.mp (hj a)).2

end
end Knuth

