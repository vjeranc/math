import Math.Shared.Minima
import Math.FourCountBounds.Minimum
import Math.FourCountBounds.BatchUpper
import Proofs.Expressions.Real.MinimumTable.Certified

namespace ThreeFours.Batch
open QDomain
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 18000

def AllTested (ns : List ℕ) := ∀ n ∈ ns, Tested n
instance (ns : List ℕ) : Decidable (AllTested ns) := by unfold AllTested; infer_instance
theorem AllTested.join {a b} (x : AllTested a) (y : AllTested b) : AllTested (a++b) :=
  fun n h => (List.mem_append.mp h).elim (x n) (y n)

theorem test_part3_0 : AllTested part3_0 := by decide +kernel
theorem test_part3_1 : AllTested part3_1 := by decide +kernel
theorem test_part3_2 : AllTested part3_2 := by decide +kernel
theorem test_part3_3 : AllTested part3_3 := by decide +kernel
theorem test_part3_4 : AllTested part3_4 := by decide +kernel
theorem test_part3_5 : AllTested part3_5 := by decide +kernel
theorem test_part3_6 : AllTested part3_6 := by decide +kernel
theorem test_part3_7 : AllTested part3_7 := by decide +kernel
theorem test_part3_8 : AllTested part3_8 := by decide +kernel
theorem test_part3_9 : AllTested part3_9 := by decide +kernel
theorem test_part3_10 : AllTested part3_10 := by decide +kernel
theorem test_part3_11 : AllTested part3_11 := by decide +kernel
theorem test_part3_12 : AllTested part3_12 := by decide +kernel
theorem test_part3_13 : AllTested part3_13 := by decide +kernel
theorem test_part3_14 : AllTested part3_14 := by decide +kernel
theorem test_part3_15 : AllTested part3_15 := by decide +kernel
theorem test_part3_16 : AllTested part3_16 := by decide +kernel
theorem test_part3_17 : AllTested part3_17 := by decide +kernel
theorem test_part3_18 : AllTested part3_18 := by decide +kernel
theorem test_part3_19 : AllTested part3_19 := by decide +kernel
theorem test_part3_20 : AllTested part3_20 := by decide +kernel
theorem test_part3_21 : AllTested part3_21 := by decide +kernel
theorem test_part3_22 : AllTested part3_22 := by decide +kernel
theorem test_part3_23 : AllTested part3_23 := by decide +kernel
theorem test_part3_24 : AllTested part3_24 := by decide +kernel
theorem test_part3_25 : AllTested part3_25 := by decide +kernel
theorem test_part3_26 : AllTested part3_26 := by decide +kernel
theorem test_part3_27 : AllTested part3_27 := by decide +kernel
theorem test_part3_28 : AllTested part3_28 := by decide +kernel
theorem test_part3_29 : AllTested part3_29 := by decide +kernel
theorem test_part3_30 : AllTested part3_30 := by decide +kernel
theorem test_part3_31 : AllTested part3_31 := by decide +kernel
theorem test_part3_32 : AllTested part3_32 := by decide +kernel
theorem test_part3_33 : AllTested part3_33 := by decide +kernel
theorem test_part3_34 : AllTested part3_34 := by decide +kernel
theorem test_part3_35 : AllTested part3_35 := by decide +kernel
theorem test_part3_36 : AllTested part3_36 := by decide +kernel
theorem test_part3_37 : AllTested part3_37 := by decide +kernel
theorem test_part3_38 : AllTested part3_38 := by decide +kernel
theorem test_part3_39 : AllTested part3_39 := by decide +kernel
theorem test_part3_40 : AllTested part3_40 := by decide +kernel
theorem test_part3_41 : AllTested part3_41 := by decide +kernel
theorem test_part3_42 : AllTested part3_42 := by decide +kernel
theorem test_part3_43 : AllTested part3_43 := by decide +kernel
theorem test_part3_44 : AllTested part3_44 := by decide +kernel
theorem test_part3_45 : AllTested part3_45 := by decide +kernel
theorem test_part3_46 : AllTested part3_46 := by decide +kernel
theorem test_part3_47 : AllTested part3_47 := by decide +kernel
theorem test_part3_48 : AllTested part3_48 := by decide +kernel
theorem test_part3_49 : AllTested part3_49 := by decide +kernel
theorem test_part3_50 : AllTested part3_50 := by decide +kernel
theorem test_part3_51 : AllTested part3_51 := by decide +kernel
theorem test_part3_52 : AllTested part3_52 := by decide +kernel
theorem test_part3_53 : AllTested part3_53 := by decide +kernel
theorem test_part3_54 : AllTested part3_54 := by decide +kernel
theorem test_part3_55 : AllTested part3_55 := by decide +kernel
theorem test_part3_56 : AllTested part3_56 := by decide +kernel
theorem test_part3_57 : AllTested part3_57 := by decide +kernel
theorem test_part3_58 : AllTested part3_58 := by decide +kernel
theorem test_part3_59 : AllTested part3_59 := by decide +kernel
theorem test_part3_60 : AllTested part3_60 := by decide +kernel
theorem test_part3_61 : AllTested part3_61 := by decide +kernel
theorem test_part3_62 : AllTested part3_62 := by decide +kernel
theorem test_part3_63 : AllTested part3_63 := by decide +kernel
theorem test_part3_64 : AllTested part3_64 := by decide +kernel
theorem test_part3_65 : AllTested part3_65 := by decide +kernel
theorem test_part3_66 : AllTested part3_66 := by decide +kernel
theorem test_part3_67 : AllTested part3_67 := by decide +kernel
theorem test_part3_68 : AllTested part3_68 := by decide +kernel
theorem test_part3_69 : AllTested part3_69 := by decide +kernel
theorem test_part3_70 : AllTested part3_70 := by decide +kernel
theorem test_part3_71 : AllTested part3_71 := by decide +kernel
theorem test_part3_72 : AllTested part3_72 := by decide +kernel
theorem test_part3_73 : AllTested part3_73 := by decide +kernel
theorem test_part3_74 : AllTested part3_74 := by decide +kernel
theorem test_part3_75 : AllTested part3_75 := by decide +kernel
theorem test_part3_76 : AllTested part3_76 := by decide +kernel
theorem test_part3_77 : AllTested part3_77 := by decide +kernel
theorem test_part3_78 : AllTested part3_78 := by decide +kernel
theorem test_part3_79 : AllTested part3_79 := by decide +kernel
theorem test_part3_80 : AllTested part3_80 := by decide +kernel
theorem test_part3_81 : AllTested part3_81 := by decide +kernel
theorem test_part3_82 : AllTested part3_82 := by decide +kernel
theorem test_part3_83 : AllTested part3_83 := by decide +kernel
theorem test_part3_84 : AllTested part3_84 := by decide +kernel
theorem test_part3_85 : AllTested part3_85 := by decide +kernel
theorem test_part3_86 : AllTested part3_86 := by decide +kernel
theorem test_part3_87 : AllTested part3_87 := by decide +kernel
theorem test_part3_88 : AllTested part3_88 := by decide +kernel
theorem test_part3_89 : AllTested part3_89 := by decide +kernel
theorem test_part3_90 : AllTested part3_90 := by decide +kernel
theorem test_part3_91 : AllTested part3_91 := by decide +kernel
theorem test_part3_92 : AllTested part3_92 := by decide +kernel

theorem lower3 : AllTested entries3 := ((((((test_part3_0 |>.join test_part3_1) |>.join (test_part3_2 |>.join (test_part3_3 |>.join test_part3_4))) |>.join ((test_part3_5 |>.join (test_part3_6 |>.join test_part3_7)) |>.join (test_part3_8 |>.join (test_part3_9 |>.join test_part3_10)))) |>.join (((test_part3_11 |>.join (test_part3_12 |>.join test_part3_13)) |>.join (test_part3_14 |>.join (test_part3_15 |>.join test_part3_16))) |>.join ((test_part3_17 |>.join (test_part3_18 |>.join test_part3_19)) |>.join (test_part3_20 |>.join (test_part3_21 |>.join test_part3_22))))) |>.join ((((test_part3_23 |>.join test_part3_24) |>.join (test_part3_25 |>.join (test_part3_26 |>.join test_part3_27))) |>.join ((test_part3_28 |>.join (test_part3_29 |>.join test_part3_30)) |>.join (test_part3_31 |>.join (test_part3_32 |>.join test_part3_33)))) |>.join (((test_part3_34 |>.join (test_part3_35 |>.join test_part3_36)) |>.join (test_part3_37 |>.join (test_part3_38 |>.join test_part3_39))) |>.join ((test_part3_40 |>.join (test_part3_41 |>.join test_part3_42)) |>.join (test_part3_43 |>.join (test_part3_44 |>.join test_part3_45)))))) |>.join (((((test_part3_46 |>.join test_part3_47) |>.join (test_part3_48 |>.join (test_part3_49 |>.join test_part3_50))) |>.join ((test_part3_51 |>.join (test_part3_52 |>.join test_part3_53)) |>.join (test_part3_54 |>.join (test_part3_55 |>.join test_part3_56)))) |>.join (((test_part3_57 |>.join (test_part3_58 |>.join test_part3_59)) |>.join (test_part3_60 |>.join (test_part3_61 |>.join test_part3_62))) |>.join ((test_part3_63 |>.join (test_part3_64 |>.join test_part3_65)) |>.join (test_part3_66 |>.join (test_part3_67 |>.join test_part3_68))))) |>.join ((((test_part3_69 |>.join (test_part3_70 |>.join test_part3_71)) |>.join (test_part3_72 |>.join (test_part3_73 |>.join test_part3_74))) |>.join ((test_part3_75 |>.join (test_part3_76 |>.join test_part3_77)) |>.join (test_part3_78 |>.join (test_part3_79 |>.join test_part3_80)))) |>.join (((test_part3_81 |>.join (test_part3_82 |>.join test_part3_83)) |>.join (test_part3_84 |>.join (test_part3_85 |>.join test_part3_86))) |>.join ((test_part3_87 |>.join (test_part3_88 |>.join test_part3_89)) |>.join (test_part3_90 |>.join (test_part3_91 |>.join test_part3_92)))))))


theorem oneOnly {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 2000000) (w : Writes 1 (n:ℝ)) :
    n ∈ entries1 := by
  by_cases hn : 265 ≤ n
  · obtain ⟨i,wi,g⟩ := w.origin hn
    have si := g.input hn
    have l := (g.bounds si).1
    have le : i < 11 := by
      by_contra! h
      have f := Nat.factorial_le h
      change 39916800 ≤ i.factorial at f
      omega
    have := wi.oneShape.natural.size
    obtain rfl|rfl : i = 6 ∨ i = 9 := by omega
    all_goals rcases g with rfl|rfl <;> decide +kernel
  have := w.oneShape.natural.size
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl :
    n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=6 ∨ n=9 ∨ n=24 := by omega
  all_goals decide +kernel

theorem checked1 : ∀ n ∈ entries1, Minimum n 1 :=
  fun n h => ExpressionCost.unit_minimum (upper1 n h) (fun _ w => Writes.positive w)
theorem checked2 : ∀ n ∈ entries2, Minimum n 2 := by
  have bounds : ∀ n ∈ entries2, 1 ≤ n ∧ n ≤ 2000000 ∧ n ∉ entries1 := by decide +kernel
  intro n h
  refine ⟨upper2 n h,?_⟩
  intro k w
  change Writes k (n:ℝ) at w
  have := w.positive
  by_contra! hn
  obtain rfl : k=1 := by omega
  obtain ⟨lo,hi,neg⟩ := bounds n h
  exact neg (oneOnly lo hi w)

theorem checked3 : ∀ n ∈ entries3, Minimum n 3 := by
  intro n h
  exact ⟨upper3 n h,fun _ w => (lower3 n h).lower w⟩

theorem exactThreeList :
    entries3.length = 2763 ∧ entries3.Nodup ∧
    ∀ n ∈ entries3, 1 ≤ n ∧ n ≤ 2000000 ∧ IsLeast {k : ℕ | Writes k (n:ℝ)} 3 := by
  have sc : List.IsChain (· < ·) entries3 := by decide +kernel
  have nd : entries3.Nodup := (List.isChain_iff_pairwise.mp sc).imp
    (fun {_ _} h => ne_of_lt h)
  refine ⟨by decide +kernel,nd,?_⟩
  intro n h
  have l := (lower3 n h).1
  exact ⟨by omega,(lower3 n h).2.1,checked3 n h⟩

#print axioms checked1
#print axioms checked2
#print axioms exactThreeList
end ThreeFours.Batch
