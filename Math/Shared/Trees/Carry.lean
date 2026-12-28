import Mathlib

/-! Scale, sums, and products. Independent of the grammar-specific reductions. -/
namespace FourCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set

section Tensor
variable {R : Type*} [CommRing R]

/-- The four coordinates of (1,x) ⊗ (1,y), in row-major order. -/
def pair (x y : R) : Fin 4 → R := ![1, y, x, x*y]

def plusMap : (Fin 4 → R) →ₗ[R] (Fin 2 → R) where
  toFun t := ![t 0, t 2 + t 1]
  map_add' a b := by ext i; fin_cases i <;> simp; ring
  map_smul' c a := by ext i; fin_cases i <;> simp [mul_add]

def timesMap : (Fin 4 → R) →ₗ[R] (Fin 2 → R) where
  toFun t := ![t 0, t 3]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

theorem pair_rules (x y : R) :
    plusMap (pair x y) = ![1,x+y] ∧ timesMap (pair x y) = ![1,x*y] :=
  ⟨rfl,rfl⟩

/-- Keeping both outputs recovers the unordered inputs over any domain. -/
theorem recover [IsDomain R] {x y u v : R} (a : x+y = u+v) (m : x*y = u*v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have t : (x-u)*(x-v)=0 := by
    calc
      _ = x*(x+y-(u+v)) + (u*v-x*y) := by ring
      _ = 0 := by rw [a,m]; ring
  rcases mul_eq_zero.mp t with p|p
  · have e := sub_eq_zero.mp p
    rw [e] at a
    exact Or.inl ⟨e,add_left_cancel a⟩
  · have e := sub_eq_zero.mp p
    rw [e,add_comm v y] at a
    exact Or.inr ⟨e,add_right_cancel a⟩

theorem residue_rules {m x y u v : ℤ} (a : x ≡ u [ZMOD m]) (b : y ≡ v [ZMOD m]) :
    x+y ≡ u+v [ZMOD m] ∧ x*y ≡ u*v [ZMOD m] := ⟨a.add b,a.mul b⟩
end Tensor

section Scale
variable {b x y z : ℝ} {i j k : ℤ}

/-- An ordinary sum needs only the relative shift in addition to the two representatives. -/
theorem scale_sum (hb : b ≠ 0) :
    x*b^i + y*b^j = b^i * (x+y*b^(j-i)) := by
  have t : b^j = b^i*b^(j-i) := by rw [← zpow_add₀ hb]; ring_nf
  rw [t]; ring

theorem normalize (hb : b ≠ 0) :
    x*b^i + y*b^j = z*b^k ↔ x*b^(i-k) + y*b^(j-k) = z := by
  rw [← mul_left_inj' (show b^k ≠ 0 by positivity) (a := x*b^(i-k) + y*b^(j-k)) (b := z)]
  rw [add_mul, mul_assoc x, mul_assoc y, ← zpow_add₀ hb, ← zpow_add₀ hb,
    sub_add_cancel, sub_add_cancel]

def choices (b x y z : ℝ) : Set (ℤ × ℤ) :=
  {p | x*b^p.1 + y*b^p.2 = z}

private theorem unique_band (hb : 2 ≤ b) (hx : 0 < x)
    (hi : z ≤ 2*(x*b^i)) (ui : x*b^i < z)
    (hj : z ≤ 2*(x*b^j)) (uj : x*b^j < z) : i=j := by
  have hb' : 1 ≤ b := by linarith
  have bp : 0 < b := by linarith
  have gap (r s : ℤ) (e : r < s) : 2*(x*b^r) ≤ x*b^s := by
    calc
      _ ≤ b*(x*b^r) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = x*b^(r+1) := by rw [zpow_add₀ bp.ne', zpow_one]; ring
      _ ≤ _ := by gcongr; omega
  rcases lt_trichotomy i j with p|p|p
  · linarith [gap i j p]
  · exact p
  · linarith [gap j i p]

/-- At most two relative exponent pairs, even for real representatives. -/
theorem two_alignments (hb : 2 ≤ b) (hx : 0 < x) (hy : 0 < y) (z : ℝ) :
    (choices b x y z).Finite ∧ (choices b x y z).ncard ≤ 2 := by
  have bp : 0 < b := by linarith
  let A := {p ∈ choices b x y z | z ≤ 2*(x*b^p.1)}
  let B := {p ∈ choices b x y z | z ≤ 2*(y*b^p.2)}
  have upper {p : ℤ × ℤ} (h : p ∈ choices b x y z) :
      x*b^p.1 < z ∧ y*b^p.2 < z := by
    change x*b^p.1 + y*b^p.2 = z at h
    rw [← h]
    constructor <;> linarith [show 0 < x*b^p.1 by positivity, show 0 < y*b^p.2 by positivity]
  have same {p q : ℤ × ℤ} (h : p ∈ choices b x y z) (g : q ∈ choices b x y z) :
      p.1 = q.1 ↔ p.2 = q.2 := by
    have e : x*b^p.1 + y*b^p.2 = x*b^q.1 + y*b^q.2 := Eq.trans h (Eq.symm g)
    have inj : Function.Injective (fun i : ℤ => b^i) :=
      (show StrictMono (fun i : ℤ => b^i) from
        fun _ _ hlt => zpow_lt_zpow_right₀ (by linarith : 1 < b) hlt).injective
    constructor
    · intro he
      rw [he] at e
      exact inj (mul_left_cancel₀ hy.ne' (add_left_cancel e))
    · intro he
      rw [he] at e
      exact inj (mul_left_cancel₀ hx.ne' (add_right_cancel e))
  have a : A.Subsingleton := by
    intro p hp q hq
    have e := unique_band hb hx hp.2 (upper hp.1).1 hq.2 (upper hq.1).1
    exact Prod.ext e ((same hp.1 hq.1).mp e)
  have c : B.Subsingleton := by
    intro p hp q hq
    have e := unique_band hb hy hp.2 (upper hp.1).2 hq.2 (upper hq.1).2
    exact Prod.ext ((same hp.1 hq.1).mpr e) e
  have cover : choices b x y z ⊆ A ∪ B := by
    intro p h
    by_cases t : z ≤ 2*(x*b^p.1)
    · exact Or.inl ⟨h,t⟩
    refine Or.inr ⟨h,?_⟩
    change x*b^p.1 + y*b^p.2 = z at h
    linarith
  have f := a.finite.union c.finite
  refine ⟨f.subset cover, (ncard_le_ncard cover f).trans ((ncard_union_le A B).trans ?_)⟩
  have a1 := (ncard_le_one a.finite).mpr (fun _ u _ v => a u v)
  have b1 := (ncard_le_one c.finite).mpr (fun _ u _ v => c u v)
  omega

theorem sharp : ((0,1) : ℤ × ℤ) ∈ choices 2 1 3 7 ∧
    ((2,0) : ℤ × ℤ) ∈ choices 2 1 3 7 := by
  norm_num [choices]

end Scale
end
end FourCost
