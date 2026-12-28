import Math.Forests.PaddedCore

/-!
# A return produces a primitive fixed forest

The padding construction runs in both directions. Starting from a palindrome
at index `d + 2`, the base core is already primitive. Each of the `d` lifts
preserves the padded conditions. The resulting forest has exactly
`(d + 2) * (d + 5) / 2` nodes, excluding the auxiliary root.
-/

namespace Forests.Tree
set_option autoImplicit false

private theorem inner_of_long {cs : List Tree} (h : Prim (.node cs)) (hl : 2 ≤ cs.length) :
    primInner (.node cs) = .node cs := by
  rw [Prim_def, prim_node] at h
  rw [primInner_node, Tree.node.inj h]
  match cs with
  | [] | [_] => simp at hl
  | a :: b :: xs => simp [contractRoot]

private theorem prim_pair {x y : Tree} (hx : primInner x = x) (hy : primInner y = y) :
    Prim (.node [x, y]) := by
  rw [Prim_def, prim_node, primList_eq, primChildrenRaw_cons, primChildrenRaw_cons,
    primChildrenRaw_nil, hx, hy]
  rfl

/-- Each A-orbit forest stays primitive even as the children of an inner node. -/
theorem primInner_A (n : ℕ) : primInner (.node (A n)) = .node (A n) := by
  induction n with
  | zero => exact primInner_leaf
  | succ n ih =>
    have h : Prim (.node [.node (A n)]) := by
      rw [Prim_def, prim_node, primList_eq, primChildrenRaw_cons, primChildrenRaw_nil, ih]
      rfl
    have hp := Prim_r _ (Prim_t _ h)
    rw [t_node, r_node_tList_A] at hp
    cases n with
    | zero => simpa only [A, W, rList, tList, List.nil_append] using primInner_singleton_leaf
    | succ n =>
      apply inner_of_long hp
      have hne : A (n+1) ≠ [] := by
        intro he
        have := forestSize_A (n+1)
        rw [he, forestSize_nil] at this
        omega
      have := List.length_pos_iff.mpr (tList_ne_nil_of_ne_nil hne)
      rw [A, W, List.length_append, rList_length, List.length_singleton]
      omega

/-- The transpose has the form `r p :: middle ++ [p]`, with p the next padding. -/
private theorem padded_middle (n : ℕ) (middle : List Tree) (h : rList middle = middle) :
    let core := Tree.node (tList (middle ++ [.node (A (n+1))]))
    hForest [core, .node (A n)] = [core, .node (A n)] := by
  intro core
  have ht : tList [core, .node (A n)] =
      r (.node (A (n+1))) :: (middle ++ [.node (A (n+1))]) := by
    unfold core
    rw [tList, tList_involutive, ← r_node_tList_A n, r_involutive]
  have hr : rList (tList [core, .node (A n)]) = tList [core, .node (A n)] := by
    rw [ht, rList, rList_append, rList_singleton, h, r_involutive]
    rfl
  rw [hForest, hr, tList_involutive]

theorem baseCore_of_return (n : ℕ) (hr : rList (A (n+2)) = A (n+2)) :
    FullPaddedCore n (baseCore n) := by
  have he : baseCore n = .node (A (n+2)) := by
    apply r_injective
    rw [baseCore, r_node_tList_A, r_node, hr]
  refine ⟨?_, padded_middle n [] rfl, ?_⟩
  · rw [he, r_node, hr]
  rw [he]
  exact prim_pair (primInner_A _) (primInner_A _)

theorem liftCore_padded (n : ℕ) (sub : Tree) (h : FullPaddedCore (n+1) sub)
    (hne : sub ≠ leaf) : FullPaddedCore n (liftCore n sub) := by
  have hr := congrArg tList h.2.1
  rw [hForest, tList_involutive] at hr
  refine ⟨congrArg Tree.node hr, padded_middle n [sub] (by rw [rList_singleton, h.1]), ?_⟩
  apply prim_pair _ (primInner_A n)
  apply inner_of_long (Prim_t _ h.2.2)
  cases sub with
  | node cs =>
    have hc : cs ≠ [] := fun he => hne (congrArg Tree.node he)
    have := List.length_pos_iff.mpr (tList_ne_nil_of_ne_nil hc)
    rw [tList, List.length_cons]
    omega

theorem returnCore_padded (n d : ℕ) (hr : rList (A (n+d+2)) = A (n+d+2)) :
    FullPaddedCore n (returnCore n d) ∧ returnCore n d ≠ leaf := by
  induction d generalizing n with
  | zero =>
    rw [returnCore]
    refine ⟨baseCore_of_return n hr, ?_⟩
    intro he
    have := size_baseCore n
    rw [he, nodeCount_leaf_val] at this
    omega
  | succ d ih =>
    rw [show n + d.succ + 2 = n + 1 + d + 2 by omega] at hr
    obtain ⟨hp, hne⟩ := ih (n+1) hr
    rw [returnCore]
    refine ⟨liftCore_padded n _ hp hne, ?_⟩
    intro he
    have := size_liftCore n (returnCore (n+1) d)
    rw [he, nodeCount_leaf_val] at this
    omega

/-- Each return at index at least two constructs a primitive fixed forest. -/
theorem returnTree_fixed (d : ℕ) (hr : rList (A (d+2)) = A (d+2)) :
    PrimFixedM2 (returnTree d) := by
  obtain ⟨hp, hne⟩ := returnCore_padded 0 d (by simpa only [zero_add] using hr)
  exact fc0_nonleaf_implies_PrimFixedM2_bookend _ hp hne

theorem returnCore_size (n d : ℕ) :
    2 * nodeCount (returnCore n d) = (d+1)*(2*n+d+6) := by
  induction d generalizing n with
  | zero => rw [returnCore, size_baseCore]; omega
  | succ d ih =>
    rw [returnCore, size_liftCore]
    nlinarith [ih (n+1)]

/-- The auxiliary root does not contribute to the forest size. -/
theorem returnTree_size (d : ℕ) :
    2 * forestSize (returnTree d).children = (d+2)*(d+5) := by
  rw [returnTree, children_node, forestSize_cons, forestSize_cons, forestSize_cons,
    forestSize_nil, nodeCount_leaf_val]
  nlinarith [returnCore_size 0 d]

private theorem known_small : ∀ x ∈ knownPrimFixedM2Trees, forestSize x.children ≤ 14 := by
  simp [knownPrimFixedM2Trees, orbit2a, orbit2b, orbit5a, orbit5b, orbit14a, orbit14b,
    nodeCount_unfold]

/-- A return after the four small indices necessarily adds a new primitive solution. -/
theorem new_tree_of_return (k : ℕ) (hk : k ≥ 5) (hr : rList (A k) = A k) :
    ∃ x : Tree, PrimFixedM2 x ∧ x ∉ knownPrimFixedM2Trees := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d+2 := ⟨k-2, by omega⟩
  refine ⟨returnTree d, returnTree_fixed d hr, ?_⟩
  intro h
  have hs := known_small _ h
  have eq := returnTree_size d
  have lower := Nat.mul_le_mul hk (show 8 ≤ d+5 by omega)
  omega

end Forests.Tree
