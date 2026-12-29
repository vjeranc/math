import Mathlib

/-! Encode finite sets of rationals as the zero sets of split polynomials.
Two successive resultants eliminate the two input variables of a binary rule. -/
set_option autoImplicit false

namespace RationalExpressions
open Polynomial
noncomputable section

/-- Multiplicity is immaterial. A nonzero scalar represents the empty set. -/
structure Encodes (p : ℚ[X]) (A : ℚ → Prop) : Prop where
  ne : p ≠ 0
  splits : p.Splits
  test : ∀ t, eval t p = 0 ↔ A t

variable {p q : ℚ[X]} {A B : ℚ → Prop}

theorem Encodes.roots (h : Encodes p A) (x : ℚ) : x ∈ p.roots ↔ A x :=
  (mem_roots h.ne).trans (h.test x)

theorem Encodes.congr (h : Encodes p A) (e : ∀ t, A t ↔ B t) : Encodes p B :=
  ⟨h.ne, h.splits, fun t => (h.test t).trans (e t)⟩

theorem point (x : ℚ) : Encodes (X - C x) (· = x) :=
  ⟨X_sub_C_ne_zero x, .X_sub_C _, fun t => by simp [sub_eq_zero]⟩

theorem Encodes.mul (h : Encodes p A) (g : Encodes q B) :
    Encodes (p*q) (fun t => A t ∨ B t) :=
  ⟨mul_ne_zero h.ne g.ne, h.splits.mul g.splits, fun t => by
    simp only [eval_mul, mul_eq_zero, h.test, g.test]⟩

theorem Encodes.scale {c : ℚ} (hc : c ≠ 0) (h : Encodes p A) :
    Encodes (C c * p) A :=
  ⟨mul_ne_zero (C_ne_zero.mpr hc) h.ne, (Splits.C _).mul h.splits, fun t => by
    simp [hc, h.test]⟩

theorem Encodes.prod {ι : Type} {s : Multiset ι} {f : ι → ℚ[X]} {P : ι → ℚ → Prop}
    (h : ∀ i ∈ s, Encodes (f i) (P i)) :
    Encodes (s.map f).prod (fun t => ∃ i ∈ s, P i t) := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero]
             exact ⟨one_ne_zero, .one, by simp⟩
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    apply ((h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))).congr
    simp [or_and_right, exists_or]

/-- Keep each distinct factor once. This can be done at every layer, since
a parent operation depends only on the two values. -/
theorem Encodes.reduce (h : Encodes p A) :
    Encodes (UniqueFactorizationMonoid.radical p) A := by
  open UniqueFactorizationMonoid in
    refine ⟨radical_ne_zero, h.splits.of_dvd h.ne radical_dvd_self, ?_⟩
  intro t
  rw [← h.test t]
  exact (dvd_iff_isRoot (a := t)).symm.trans <|
    (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible
      (irreducible_X_sub_C t) h.ne).trans dvd_iff_isRoot

/-- Strip the entire factor at zero before using a polynomial for denominators. -/
def withoutZero (p : ℚ[X]) := p /ₘ (X - C 0) ^ rootMultiplicity 0 p

theorem Encodes.withoutZero (h : Encodes p A) :
    Encodes (RationalExpressions.withoutZero p) (fun t => A t ∧ t ≠ 0) := by
  have hn := eval_divByMonic_pow_rootMultiplicity_ne_zero 0 h.ne
  have he : (X - C 0) ^ rootMultiplicity 0 p * RationalExpressions.withoutZero p = p := by
    exact pow_mul_divByMonic_rootMultiplicity_eq p 0
  refine ⟨right_ne_zero_of_mul (he.trans_ne h.ne),
    h.splits.of_dvd h.ne (dvd_of_mul_left_eq _ he), ?_⟩
  intro t
  by_cases ht : t = 0
  · subst t
    exact iff_of_false hn (fun h => h.2 rfl)
  rw [← h.test t, and_iff_left ht]
  conv_rhs => rw [← he, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  simp [ht]

/-- Resultant in the outer variable, lifting the input coefficients by f. -/
def eliminate {R : Type} [CommRing R] (f : ℚ →+* R) (p : ℚ[X]) (g : R[X]) : R :=
  (p.map f).resultant g (p.map f).natDegree g.natDegree

theorem eliminate_eq {R : Type} [CommRing R] [IsDomain R]
    (f : ℚ →+* R) (h : p.Splits) (g : R[X]) :
    eliminate f p g = f (p.leadingCoeff ^ g.natDegree) *
      (p.roots.map (fun x => eval (f x) g)).prod := by
  rw [eliminate, resultant_eq_prod_eval _ _ _ le_rfl (h.map f),
    leadingCoeff_map_of_injective f.injective,
    ← roots_map_of_injective_of_card_eq_natDegree f.injective h.natDegree_eq_card_roots.symm,
    Multiset.map_map, map_pow]
  rfl

/-- The variables, from innermost to outermost, are output, left input, right input. -/
def pair (p q : ℚ[X]) (g : ℚ[X][X][X]) : ℚ[X] :=
  eliminate C p (eliminate (C.comp C) q g)

theorem Encodes.pair {g : ℚ[X][X][X]} {F : ℚ → ℚ → ℚ → Prop}
    (hp : Encodes p A) (hq : Encodes q B)
    (step : ∀ x y, A x → B y → Encodes (eval (C x) (eval (C (C y)) g)) (F x y)) :
    Encodes (RationalExpressions.pair p q g) (fun t => ∃ x y, A x ∧ B y ∧ F x y t) := by
  rw [RationalExpressions.pair, eliminate_eq _ hp.splits]
  apply Encodes.scale (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp.ne))
  have inner (x : ℚ) (hx : x ∈ p.roots) :
      Encodes (eval (C x) (eliminate (C.comp C) q g)) (fun t => ∃ y ∈ q.roots, F x y t) := by
    rw [eliminate_eq _ hq.splits, eval_mul, eval_multiset_prod, Multiset.map_map]
    simp only [RingHom.comp_apply, eval_C, Function.comp_def]
    apply Encodes.scale (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq.ne))
    exact Encodes.prod fun y hy => step x y ((hp.roots x).mp hx) ((hq.roots y).mp hy)
  apply (Encodes.prod inner).congr
  simp only [hp.roots, hq.roots]
  exact fun _ => ⟨fun ⟨x, a, y, b, e⟩ => ⟨x, y, a, b, e⟩,
    fun ⟨x, y, a, b, e⟩ => ⟨x, a, y, b, e⟩⟩

end
end RationalExpressions
