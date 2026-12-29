import Math.RationalExpressions.Elimination

/-! Intersect a polynomial zero set with a finite target set, counting each hit once. -/
set_option autoImplicit false
namespace RationalExpressions
open Polynomial
noncomputable section

def grid (s : Finset ℚ) : ℚ[X] := ∏ t ∈ s, (X - C t)

theorem Encodes.count {p : ℚ[X]} {A : ℚ → Prop} (hp : Encodes p A) (s : Finset ℚ) :
    {t : ℚ | t ∈ s ∧ A t}.ncard = (gcd p (grid s)).natDegree := by
  let d := gcd p (grid s)
  have gs : (grid s).Splits := Splits.prod fun i _ => Splits.X_sub_C i
  have gn : grid s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => X_sub_C_ne_zero t
  have gd : d ∣ grid s := gcd_dvd_right _ _
  have dn : d ≠ 0 := ne_zero_of_dvd_ne_zero gn gd
  have dup : d.roots.Nodup := by
    apply Multiset.nodup_of_le (roots.le_of_dvd gn gd)
    rw [grid, roots_prod_X_sub_C]
    exact s.nodup
  have eq : {t : ℚ | t ∈ s ∧ A t} = (d.roots.toFinset : Set ℚ) := by
    ext t
    have mem : (grid s).IsRoot t ↔ t ∈ s := by
      rw [← mem_roots gn, grid, roots_prod_X_sub_C]
      rfl
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots dn, d]
    rw [← dvd_iff_isRoot, dvd_gcd_iff, dvd_iff_isRoot, dvd_iff_isRoot, mem]
    exact and_comm.trans (and_congr (hp.test t).symm Iff.rfl)
  rw [eq, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup dup,
    (gs.of_dvd gn gd).natDegree_eq_card_roots]

/-- The polynomial with a simple zero at each integer from 0 to N inclusive. -/
def integerGrid (N : ℕ) := grid ((Finset.range (N+1)).image (fun i : ℕ => (i : ℚ)))

theorem Encodes.count_naturals {p : ℚ[X]} {A : ℚ → Prop} (hp : Encodes p A)
    {N : ℕ} (bound : ∀ m : ℕ, A m → m ≤ N) :
    {m : ℕ | A m}.ncard = (gcd p (integerGrid N)).natDegree := by
  rw [integerGrid, ← hp.count, ← Set.ncard_image_of_injective _ (Nat.cast_injective (R := ℚ))]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, Nat.lt_succ_iff.mpr (bound m hm), rfl⟩, hm⟩
  · rintro ⟨⟨m, _, rfl⟩, hm⟩
    exact ⟨m, hm, rfl⟩

end
end RationalExpressions
