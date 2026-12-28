import Math.Forests.Orbits

/-!
# The A-orbit and reversal symmetry

At each step reverse the transpose of the previous forest and append a leaf.
The forest at step `n` has size `n`. From step two onward consecutive forests
cannot both be symmetric. The stronger conjecture `NoReturn` remains open.
-/

namespace Forests
namespace Tree

def A : Nat → List Tree
  | 0 => []
  | n + 1 => W (A n) ++ [leaf]

def hForest (f : List Tree) : List Tree := tList (rList (tList f))

def NoReturn : Prop :=
  ∀ n, rList (A n) = A n → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4

def StartsNonleaf (f : List Tree) : Prop :=
  ∃ c cs rest, f = .node (c :: cs) :: rest

def TopBoundaryMismatch (f : List Tree) : Prop :=
  StartsNonleaf f ∧ ∃ init, f = init ++ [leaf]

theorem rList_A_succ (n : Nat) :
    rList (A (n + 1)) = leaf :: tList (A n) := by
  simp [A, W, rList_append, rList_involutive, leaf]

theorem hForest_eq_tList_A_succ (n : Nat) :
    hForest [.node (A n)] = tList (A (n + 1)) := by
  unfold hForest
  simp +decide [A]
  congr

theorem hForest_fixed_iff_A_palindrome (n : Nat) :
    hForest [.node (A n)] = [.node (A n)] ↔ rList (A (n + 1)) = A (n + 1) := by
  rw [hForest_eq_tList_A_succ, rList_A_succ]
  constructor
  · intro h
    simpa only [tList_involutive, tList_singleton_node] using (congrArg tList h).symm
  · intro h
    rw [← h, tList_cons_leaf, tList_involutive]

theorem forestSize_A (n : Nat) : forestSize (A n) = n := by
  induction n with
  | zero => simp [A]
  | succ n ih =>
    simp only [A, W, forestSize_append]
    rw [forestSize_rList, forestSize_tList, ih]
    simp

theorem A_ends_leaf_of_pos {n : Nat} (hn : n > 0) :
    ∃ init, A n = init ++ [leaf] := by
  cases n with
  | zero => omega
  | succ m => exact ⟨W (A m), rfl⟩

theorem A_succ_length_eq_leftSpine (n : Nat) :
    (A (n + 1)).length = leftSpine (A n) + 1 := by
  simp [A, W, rList_length, tList_length_eq_leftSpine, Nat.add_comm]

private theorem A_succ_starts_leaf_of_rfixed (n : Nat)
    (hfix : rList (A (n + 1)) = A (n + 1)) :
    ∃ rest, A (n + 1) = leaf :: rest := by
  exact ⟨tList (A n), hfix.symm.trans (rList_A_succ n)⟩

private theorem A_rest_ne_nil_of_starts_leaf_ge_two {n : Nat} {rest : List Tree}
    (hn : n ≥ 2) (hA : A n = leaf :: rest) : rest ≠ [] := by
  intro hrest
  have hsize := congrArg forestSize hA
  rw [forestSize_A] at hsize
  simp [hrest, leaf] at hsize
  omega

theorem A_startsNonleaf_or_next_startsNonleaf (n : Nat) (hn : n ≥ 2) :
    StartsNonleaf (A n) ∨ StartsNonleaf (A (n + 1)) := by
  cases hA : A n with
  | nil =>
      have hsize := congrArg forestSize hA
      rw [forestSize_A] at hsize
      simp at hsize
      omega
  | cons t rest =>
      cases t with
      | node cs =>
          cases cs with
          | cons c cs =>
              exact Or.inl ⟨c, cs, rest, rfl⟩
          | nil =>
              have hrest : rest ≠ [] := A_rest_ne_nil_of_starts_leaf_ge_two hn hA
              have htail_ne : rList (tList rest) ≠ [] :=
                rList_ne_nil (tList_ne_nil_of_ne_nil hrest)
              rcases List.exists_cons_of_ne_nil htail_ne with ⟨c, cs, hcs⟩
              refine Or.inr ⟨c, cs, [leaf], ?_⟩
              change W (A n) ++ [leaf] = .node (c :: cs) :: [leaf]
              rw [hA]
              simp [W, rList, leaf, hcs]

theorem A_startsNonleaf_not_rfixed {n : Nat}
    (h : StartsNonleaf (A (n + 1))) :
    rList (A (n + 1)) ≠ A (n + 1) := by
  intro hfix
  rcases h with ⟨c, cs, rest, hA⟩
  rcases A_succ_starts_leaf_of_rfixed n hfix with ⟨rest', hleaf⟩
  rw [hA] at hleaf
  injection hleaf with hhead _
  simp [leaf] at hhead

theorem A_depth_one_bounded_gap (n : Nat) (hn : n ≥ 2) :
    TopBoundaryMismatch (A n) ∨ TopBoundaryMismatch (A (n + 1)) := by
  rcases A_startsNonleaf_or_next_startsNonleaf n hn with h | h
  · exact Or.inl ⟨h, A_ends_leaf_of_pos (by omega)⟩
  · exact Or.inr ⟨h, A_ends_leaf_of_pos (by omega)⟩

theorem A_rfixed_bounded_gap_depth_one (n : Nat) (hn : n ≥ 2) :
    rList (A n) ≠ A n ∨ rList (A (n + 1)) ≠ A (n + 1) := by
  cases n with
  | zero => omega
  | succ m =>
    exact (A_startsNonleaf_or_next_startsNonleaf (m + 1) hn).imp
      A_startsNonleaf_not_rfixed A_startsNonleaf_not_rfixed

theorem A_no_consecutive_rfixed_ge_two (n : Nat) (hn : n ≥ 2) :
    ¬ (rList (A n) = A n ∧ rList (A (n + 1)) = A (n + 1)) := by
  rintro ⟨h, h'⟩
  exact (A_rfixed_bounded_gap_depth_one n hn).elim (fun ne => ne h) (fun ne => ne h')

end Tree
end Forests
