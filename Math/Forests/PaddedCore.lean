import Math.Forests.AOrbit
import Math.Forests.Fixed

/-!
# Padded cores

For a fixed primitive forest of the form `[leaf, core, leaf]`, the middle
tree satisfies the padded conditions at depth zero. Each step inward replaces
the right padding by the next term of A.
-/

namespace Forests.Tree

theorem bookend_core_r_fixed {core : Tree}
    (hfix : PrimFixedM2 (.node [leaf, core, leaf])) :
    r core = core := by
  cases hfix;
  rename_i h₁ h₂;
  have := r_fixed_of_m2 _ h₂;
  cases this' : core ; simp_all +decide [ Tree.r ]

theorem bookend_core_padded {core : Tree}
    (hfix : PrimFixedM2 (.node [leaf, core, leaf])) :
    hForest [core, leaf] = [core, leaf] := by
  cases hfix;
  unfold hForest;
  rename_i h1 h2;
  have := m2_orbit_pair ( Tree.node [ leaf, core, leaf ] ) h2;
  simp_all +decide [ Tree.t, Tree.r ]

theorem bookend_core_full_padded {core : Tree}
    (hfix : PrimFixedM2 (.node [leaf, core, leaf])) :
    Prim core ∧ r core = core ∧ hForest [core, leaf] = [core, leaf] := by
  refine ⟨?_, bookend_core_r_fixed hfix, bookend_core_padded hfix⟩
  · rcases hfix with ⟨hp, _⟩
    rcases core with ⟨cs⟩
    cases cs with
    | nil => simp [Prim, prim, squeezeOuter]
    | cons c cs =>
      exact Prim_core_of_Prim_bookend hp (by simp [leaf])

def FullPaddedCore (n : Nat) (core : Tree) : Prop :=
  r core = core ∧
  hForest [core, .node (A n)] = [core, .node (A n)] ∧
  Prim (.node [core, .node (A n)])

instance : DecidablePred (FullPaddedCore n) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def baseCore (n : Nat) : Tree :=
  .node (tList [.node (A (n + 1))])

def liftCore (n : Nat) (sub : Tree) : Tree :=
  .node (tList [sub, .node (A (n + 1))])

theorem Prim_core_leaf_of_Prim_bookend {core : Tree}
    (hp : Prim (.node [leaf, core, leaf])) :
    Prim (.node [core, leaf]) := by
  simp only [Prim] at hp ⊢
  simp only [prim, primList, squeezeOuter, primChildrenRaw, squeezeMid] at hp ⊢
  simp only [primInner_leaf] at hp ⊢
  rcases h : core.primInner with ( _ | ⟨ x ⟩ ) <;> simp_all +decide

theorem bookend_core_is_fullPadded {core : Tree}
    (hfix : PrimFixedM2 (.node [leaf, core, leaf])) :
    FullPaddedCore 0 core := by
  have ⟨_, hr, hh⟩ := bookend_core_full_padded hfix
  refine ⟨hr, ?_, ?_⟩
  · show hForest [core, .node (A 0)] = [core, .node (A 0)]
    simp only [A]; exact hh
  · show Prim (.node [core, .node (A 0)])
    simp only [A]
    exact Prim_core_leaf_of_Prim_bookend hfix.1

theorem hForest_leaf_padding_iff (n : Nat) :
    hForest [leaf, .node (A n)] = [leaf, .node (A n)] ↔ rList (A (n + 1)) = A (n + 1) := by
  convert hForest_fixed_iff_A_palindrome n using 1;
  unfold hForest; simp +decide [ tList_cons_leaf ] ;

theorem FullPaddedCore_leaf_palindrome (n : Nat) (h : FullPaddedCore n leaf) :
    rList (A (n + 1)) = A (n + 1) := by
  exact (hForest_leaf_padding_iff n).mp h.2.1

theorem no_FullPaddedCore_node_leaf (n : Nat) (_hn : n ≥ 1) :
    ¬FullPaddedCore n (.node [leaf]) := by
  unfold FullPaddedCore;
  simp +decide [ hForest, tList, rList ]

theorem fc0_nonleaf_implies_PrimFixedM2_bookend (core : Tree)
    (h : FullPaddedCore 0 core) (hne : core ≠ leaf) :
    PrimFixedM2 (.node [leaf, core, leaf]) := by
      have h_prim : Prim (.node [leaf, core, leaf]) := by
        cases h;
        cases core ; simp_all +decide [ Tree.prim ];
        cases ‹List Tree› <;> simp_all +decide [ squeezeMid, squeezeOuter ];
      obtain ⟨h_r, h_hForest, h_prim⟩ := h;
      constructor;
      · assumption;
      · simp +decide [ FixedM2, h_r ];
        simpa only [hForest, A, leaf] using h_hForest

theorem r_node_tList_A (n : Nat) :
    r (.node (tList [.node (A n)])) = .node (A (n + 1)) := by
  simp +decide [ Tree.r, Tree.rList, A, W ]

/-- Start at a base core and undo exactly `d` descent steps. -/
def returnCore (n : ℕ) : ℕ → Tree
  | 0 => baseCore n
  | d + 1 => liftCore n (returnCore (n + 1) d)

/-- Candidate bookended forest for a return at index `d + 2`. -/
def returnTree (d : ℕ) : Tree := .node [leaf, returnCore 0 d, leaf]

theorem size_baseCore (n : ℕ) : nodeCount (baseCore n) = n + 3 := by
  rw [baseCore, nodeCount_unfold, forestSize_tList, forestSize_cons, nodeCount_unfold,
    forestSize_A, forestSize_nil]
  omega

theorem size_liftCore (n : ℕ) (sub : Tree) :
    nodeCount (liftCore n sub) = nodeCount sub + n + 3 := by
  rw [liftCore, nodeCount_unfold, forestSize_tList, forestSize_cons, forestSize_cons,
    nodeCount_unfold, forestSize_A, forestSize_nil]
  omega

end Forests.Tree
