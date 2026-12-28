import Proofs.Knuth.FromFour.Forecast

/-! Side information costs two shorter prefixes and a fixed number
of residue classes. The latter handle integer carries and endpoint cells. -/
namespace Knuth.Code
open Box Finset
noncomputable section
open Classical

variable {a x y : ℝ} {w H i j k l m n : ℕ} {X : Finset ℝ}

theorem representatives (m : ℕ) :
    ∃ X : Finset ℝ, X.card = prefixes m ∧ (∀ t ∈ X, t ∈ witnesses m) ∧
      ∀ x ∈ X, ∀ y ∈ X, cell m x = cell m y → x = y := by
  let W := Box.grid (witnesses m) m
  have H (u : ℤ) (hu : u ∈ W) := (mem_grid (witness_unit m)).mp hu
  choose! f hf he using H
  refine ⟨W.image f,card_image_of_injOn ?_,?_,?_⟩
  · intro u hu v hv h
    exact (he _ hu).symm.trans ((congrArg (cell m) h).trans (he _ hv))
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact hf _ hu
  intro x hx y hy h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [he _ hu,he _ hv] at h
  rw [h]

abbrev Key := ℤ × ℤ × ℤ × ℤ × ℤ

def key (a : ℝ) (H m n l k : ℕ) (x : ℝ) : Key :=
  (cell n (Int.fract (out k x)), cell l x, cell l (coord a x) % 16,
   cell m x % 16, ⌊out k x⌋ % (2^H + 100))

def overhead (H : ℕ) := 16 * (16 * (2^H + 100))

theorem key_count (hw : Window m k) (hn : n ≤ m) (hl : l ≤ m)
    (hx : ∀ t ∈ X, t ∈ witnesses m) :
    (X.image (key a H m n l k)).card ≤ prefixes n * (prefixes l * overhead H) := by
  let R := Ico (0:ℤ) 16
  let U := Ico (0:ℤ) (2^H+100)
  let W := Box.grid (witnesses n) n ×ˢ Box.grid (witnesses l) l ×ˢ R ×ˢ R ×ˢ U
  have hu : U.card = 2^H+100 := by
    unfold U
    rw [Int.card_Ico,sub_zero]
    conv_rhs => rw [← Int.toNat_natCast (2^H+100)]
    push_cast
    rfl
  have hc : W.card = prefixes n * (prefixes l * overhead H) := by
    simp only [W,card_product,hu,show R.card = 16 by rfl]
    rfl
  rw [← hc]
  apply card_le_card
  intro v hv
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hv
  have hr (z : ℤ) : z%16 ∈ R := mem_Ico.mpr
    ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  exact mem_product.mpr ⟨entry (witness_unit _) (witness_mono hn (finite_step hw (hx x hx'))) _,
    mem_product.mpr ⟨entry (witness_unit _) (witness_mono hl (hx _ hx')) _,
    mem_product.mpr ⟨hr _,mem_product.mpr ⟨hr _,mem_Ico.mpr
      ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩⟩⟩⟩⟩

theorem key_reads (g : Guard a H) (hw : Window m k) (hl : H+w ≤ l)
    (hk : k ≤ n) (hn : m ≤ k+n) (hm : 2*k ≤ m)
    (hX : ∀ t ∈ X, t ∈ witnesses m)
    (hu : ∀ x ∈ X, ∀ y ∈ X, cell m x = cell m y → x = y) (u : Key) :
    Reads (X.filter fun x => key a H m n l k x = u) (coord a)
      (error X (coord a) m w H k) l m := by
  constructor
  · intro x hx y hy
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    have hh := h₁.trans h₂.symm
    simp only [key,Prod.mk.injEq] at hh
    apply mod_cell _ hh.2.2.1
    linarith [coord_upper a (hX x hx).1 (hX y hy).1, close_of_cell hh.2.1,width_pos l]
  · intro i hi _ x hx y hy hp gx gy
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    have hh := h₁.trans h₂.symm
    simp only [key,Prod.mk.injEq] at hh
    by_cases h : i+H ≤ k
    · exact child g hw hx hy hX hk hh.1 (by omega) (by omega) h hm hp gx gy
    have he := last_cell hw (hX x hx) (hX y hy) hn hh.1 (by omega) hp hh.2.2.2.2 hh.2.2.2.1
    rw [hu x hx y hy he]
  exact fun x hx y hy hp => by
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    have hh := h₁.trans h₂.symm
    simp only [key,Prod.mk.injEq] at hh
    exact hu x hx y hy (last_cell hw (hX x hx) (hX y hy) hn hh.1 (by omega) hp
      hh.2.2.2.2 hh.2.2.2.1)

end
end Knuth.Code
