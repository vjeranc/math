import Proofs.Knuth.FromFour.Corrections

/-!
A standalone quantitative consequence for the actual reachability set.
The count concerns positive integers, with no restriction on the sizes
of intermediate expressions.
-/
namespace Knuth
open Real Set OMA.S_oeis_a242465
noncomputable section
open Classical

def reachableTo (N : ℕ) :=
  (Finset.range (N+1)).filter (fun n : ℕ => 0 < n ∧ Reachable (n:ℝ))

def count (N : ℕ) := (reachableTo N).card

private def zoomLevel (m : ℕ) := Nat.log 2 m + 1
private def valueAt (m : ℕ) (x : ℝ) := tower (x + (zoomLevel m:ℝ))

private theorem value_bounds {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 6) :
    (2:ℝ)^m ≤ valueAt m x ∧ valueAt m x ≤ (2:ℝ)^(128*m) := by
  have h₁ : m ≤ 2^zoomLevel m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have h₂ : 2^zoomLevel m ≤ 2*m := by
    rw [zoomLevel,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hl : (m:ℝ) ≤ 2^zoomLevel m := by exact_mod_cast h₁
  have hu : (2:ℝ)^zoomLevel m ≤ 2*m := by exact_mod_cast h₂
  have ha : 1 ≤ exp₂ x := Real.one_le_rpow (by norm_num) hx.1
  have hb : exp₂ x ≤ 64 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show x ≤ (↑(6:ℕ):ℝ) by simpa using hx.2)
    rw [Real.rpow_natCast] at hh
    exact hh.trans (by norm_num)
  change _ ≤ exp₂ (exp₂ (x+(zoomLevel m:ℝ))) ∧ exp₂ (exp₂ (x+(zoomLevel m:ℝ))) ≤ _
  rw [eadd,enat,← enat m,← enat (128*m)]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact hl.trans (le_mul_of_one_le_left (by positivity) ha)
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    exact (mul_le_mul hb hu (by positivity) (by norm_num)).trans_eq (by ring)

private theorem lower_exp {a b : ℝ} (hab : b ≤ a) :
    (a-b)*exp₂ b ≤ 2*(exp₂ a - exp₂ b) := by
  have hh : 1/2 ≤ log 2 := by
    have H := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at H
    linarith
  have H := Real.log_le_sub_one_of_pos (ep (a-b))
  rw [exp₂,log_rpow (by norm_num)] at H
  have H' : (a-b)/2 + 1 ≤ exp₂ a / exp₂ b := by
    rw [← esub]
    unfold exp₂
    nlinarith
  rw [le_div_iff₀ (ep b)] at H'
  linarith

private theorem close_values {m : ℕ} (hm : 2 ≤ m) {x y : ℝ} (hy : y ∈ Icc (0:ℝ) 6)
    (hxy : y ≤ x) (h : valueAt m x - valueAt m y ≤ 3) : x-y ≤ 12 * width m := by
  let a := x + (zoomLevel m:ℝ)
  let b := y + (zoomLevel m:ℝ)
  have he : b ≤ a := by unfold a b; linarith
  have hb : 1 ≤ exp₂ b := Real.one_le_rpow (by norm_num)
    (add_nonneg hy.1 (by positivity))
  have H₁ := (le_mul_of_one_le_right (sub_nonneg.mpr he) hb).trans (lower_exp he)
  have he' : exp₂ b ≤ exp₂ a := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  have H₂ := lower_exp he'
  have H₃ : (2:ℝ)^m ≤ exp₂ (exp₂ b) := (value_bounds hm hy).1
  have H₄ := mul_le_mul_of_nonneg_left H₃ (sub_nonneg.mpr he')
  have H₅ := mul_le_mul_of_nonneg_right H₁ (show 0 ≤ (2:ℝ)^m by positivity)
  have eq : a-b = x-y := by unfold a b; ring
  change exp₂ (exp₂ a) - exp₂ (exp₂ b) ≤ 3 at h
  rw [eq] at H₅
  rw [width,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith

private theorem equal_cell {m : ℕ} (hm : 2 ≤ m) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 6) (hy : y ∈ Icc (0:ℝ) 6)
    (h : |valueAt m x - valueAt m y| ≤ 3) (he : cell m x % 16 = cell m y % 16) :
    cell m x = cell m y := by
  have H : |x-y| ≤ 12*width m := by
    rcases le_total x y with hxy|hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact close_values hm hx hxy ((le_abs_self _).trans (by rwa [abs_sub_comm]))
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact close_values hm hy hyx ((le_abs_self _).trans h)
  rw [width,← div_eq_mul_inv,le_div_iff₀ (by positivity), mul_comm,
    ← abs_of_pos (by positivity : 0 < (2:ℝ)^m), ← abs_mul,abs_le] at H
  have hh : (↑(cell m x):ℝ) < (↑(cell m y):ℝ)+13 ∧ (↑(cell m y):ℝ) < (↑(cell m x):ℝ)+13 := by
    unfold cell
    constructor <;> linarith [Int.floor_le ((2:ℝ)^m*x), Int.lt_floor_add_one ((2:ℝ)^m*x),
      Int.floor_le ((2:ℝ)^m*y), Int.lt_floor_add_one ((2:ℝ)^m*y)]
  have h₁ : cell m x < cell m y + 13 := by exact_mod_cast hh.1
  have h₂ : cell m y < cell m x + 13 := by exact_mod_cast hh.2
  omega

theorem phase_count {m : ℕ} (hm : 2 ≤ m) :
    ∃ s : Finset ℤ, s.card ≤ 16 * count (2^(128*m)) ∧ ∀ x ∈ phases ∩ Icc 0 6, cell m x ∈ s := by
  let S := phases ∩ Icc 0 6
  let keys := (Finset.Ico (0:ℤ) 16) ×ˢ reachableTo (2^(128*m))
  let good (x : ℝ) (i : ℤ × ℕ) := x ∈ S ∧ cell m x % 16 = i.1 ∧
    valueAt m x - 2 < (i.2:ℝ) ∧ (i.2:ℝ) < valueAt m x + 1
  let f := fun i => if h : ∃ x, good x i then cell m h.choose else 0
  have hcard : keys.card = 16 * count (2^(128*m)) := by
    unfold keys
    rw [Finset.card_product,show (Finset.Ico (0:ℤ) 16).card = 16 by decide]
    rfl
  refine ⟨keys.image f,Finset.card_image_le.trans_eq hcard,fun x hx => ?_⟩
  obtain ⟨q,hq,hl,hr⟩ := approximate (a:=valueAt m x-1) (b:=valueAt m x+1)
    hx.1 (zoomLevel m) (by unfold valueAt; linarith) (by unfold valueAt; linarith)
  obtain ⟨lo,hi⟩ := value_bounds hm hx.2
  have hp : (4:ℝ) ≤ 2^m := by
    exact le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) hm)
  have hqp : (0:ℝ) < q := by linarith
  have hqt : (q:ℝ) < 2^(128*m)+1 := by linarith
  let i := (cell m x % 16,q)
  have hm' : i ∈ keys := Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast hqt),
      by exact_mod_cast hqp,hq⟩⟩
  have h : ∃ z, good z i := ⟨x,hx,rfl,by change valueAt m x-2 < q; linarith,hr⟩
  refine Finset.mem_image.mpr ⟨i,hm',?_⟩
  simp only [f,dite_eq_left h]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.choose_spec
  apply equal_cell hm h₁.2 hx.2 _ h₂
  change valueAt m h.choose-2 < q at h₃
  change (q:ℝ) < valueAt m h.choose+1 at h₄
  rw [abs_le]
  constructor <;> linarith

/-- An unconditional lower bound on the number of reachable integers
along an unbounded sequence, using integer logarithms throughout. -/
theorem reachable_growth (N : ℕ) :
    ∃ m ≥ N, m < (Nat.log 2 (16 * count (2^(128*m))))^32 := by
  by_contra! h
  apply not_prefixBound
  refine ⟨max N 2,fun m hm => ?_⟩
  obtain ⟨s,hs,hc⟩ := phase_count (m:=m) (by omega)
  exact ⟨s,(Nat.pow_le_pow_left (Nat.log_mono_right hs) 32).trans (h m (by omega)),hc⟩

end
end Knuth
