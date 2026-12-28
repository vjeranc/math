import Math.Forests.Orbits
import Math.Forests.Operations

/-!
# Comparing the forest equation and the tree equation

A new outer root packages an arbitrary forest as a single tree. The extra
root is excluded from the node count of the forest.
-/

namespace Forests.Tree

/-- The proposed list of reduced representatives, including the empty forest. -/
def knownPrimFixedM2Trees : List Tree :=
  [leaf, .node [leaf], orbit2a, orbit2b, orbit5a, orbit5b, orbit14a, orbit14b]

/-- The equation on the forest itself, with operators applied from right to left. -/
def FixedRTRT (f : List Tree) : Prop := rList (tList (rList (tList f))) = f

/-- Mirror symmetry in both orientations of a forest. -/
def SymmetricPair (f : List Tree) : Prop := rList f = f ∧ rList (tList f) = tList f

theorem fixed_iff_commute (f : List Tree) :
    FixedRTRT f ↔ rList (tList f) = tList (rList f) := by
  constructor
  · intro h
    unfold FixedRTRT at h
    simpa using congrArg (fun g => tList (rList g)) h
  · intro h
    unfold FixedRTRT
    rw [h, tList_involutive, rList_involutive]

theorem fixed_iff_m2 (f : List Tree) : FixedRTRT f ↔ FixedM2 (.node f) := by
  rw [fixed_iff_commute]
  change _ ↔ node (tList (rList (tList (rList f)))) = node f
  rw [Tree.node.injEq]
  constructor
  · intro h
    rw [← h, rList_involutive, tList_involutive]
  · intro h
    simpa using (congrArg (fun g => rList (tList g)) h).symm

/-- The same equation in the notation used for the composition families. -/
theorem fixed_iff_iterate (f : Forest) : FixedRTRT f ↔ Families.Miterate 2 f = f := by
  rw [fixed_iff_m2, FixedM2, Families.m_node, Families.m_node, Tree.node.injEq]
  rfl

theorem fixed_iff_symmetries (f : List Tree) : FixedRTRT f ↔ SymmetricPair f := by
  constructor
  · intro h
    have hm := (fixed_iff_m2 f).mp h
    exact ⟨node.inj (r_fixed_of_m2 _ hm), node.inj (r_fixed_t_of_m2 _ hm)⟩
  · rintro ⟨hr, ht⟩
    rw [fixed_iff_commute, hr, ht]

theorem fixed_prim {f : List Tree} (h : FixedRTRT f) :
    PrimFixedM2 (node (primList f)) := by
  have hm := (fixed_iff_m2 f).mp h
  exact ⟨Prim_prim (.node f), FixedM2_prim_of_FixedM2 _ hm⟩

end Forests.Tree
