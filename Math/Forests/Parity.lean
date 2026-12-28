import Math.Forests.Operations

/-! A nonempty forest and its image under M have one more leaf in total
than the number of nodes of the original forest. In particular, even size
precludes a fixed point of an odd iterate. -/

namespace Forests.Families
open Forests.Tree (forestSize)

/-- Sum of the leaf counts of all trees in a forest. -/
def leafCount : Forest → Nat
  | [] => 0
  | .node a :: b => (if a = [] then 1 else leafCount a) + leafCount b

@[simp] theorem leafCount_nil : leafCount [] = 0 := by rw [leafCount]

theorem leafCount_cons (a b : Forest) :
    leafCount (S a :: b) = (if a = [] then 1 else leafCount a) + leafCount b := by
  rw [S, leafCount]

@[simp] theorem leafCount_append (f g : Forest) :
    leafCount (f ++ g) = leafCount f + leafCount g := by
  induction f with
  | nil => simp
  | cons t f ih =>
    cases t with
    | node a => simp only [List.cons_append, leafCount, ih, Nat.add_assoc]

@[simp] theorem RForest_leafCount (f : Forest) :
    leafCount (RForest f) = leafCount f := by
  induction f using Tree.tList.induct with
  | case1 => rfl
  | case2 a b hb ha =>
    change leafCount (RForest b ++ [S (RForest a)]) = leafCount (S a :: b)
    simp only [leafCount_append, leafCount_cons, leafCount_nil, R_nil_iff, ha, hb]
    omega

/-- A single tree is regarded as a forest with one root. -/
abbrev treeLeafCount (t : Tree) := leafCount [t]

theorem S_leafCount_nil : treeLeafCount (S []) = 1 := by
  simp [treeLeafCount, leafCount_cons]

theorem S_leafCount_of_ne_nil {f : Forest} (h : f ≠ []) :
    treeLeafCount (S f) = leafCount f := by
  simp [treeLeafCount, leafCount_cons, h]

theorem treeLeafCount_append_singleton (f : Forest) (t : Tree) :
    treeLeafCount (S (f ++ [t])) = leafCount f + treeLeafCount t := by
  rw [S_leafCount_of_ne_nil (by simp), leafCount_append]

theorem RTree_leafCount (t : Tree) : treeLeafCount (RTree t) = treeLeafCount t :=
  RForest_leafCount [t]

/-- For nonempty forests the leaf counts add to one more than the size. -/
theorem T_leaf_sum (f : Forest) :
    leafCount (T f) + leafCount f = forestSize f + (if f = [] then 0 else 1) := by
  induction f using Tree.tList.induct with
  | case1 => simp
  | case2 a b hb ha =>
    simp only [show T (.node a :: b) = S (T b) :: T a from T_cons_node a b,
      T_nil_iff, S, leafCount, Tree.forestSize_cons, Tree.nodeCount_unfold]
    by_cases h : a = [] <;> by_cases k : b = [] <;> simp [h, k] at * <;> omega

theorem T_leaf_parity_nonempty (f : Forest) (h : f ≠ []) :
    (leafCount (T f) + leafCount f + forestSize f) % 2 = 1 := by
  rw [T_leaf_sum, ite_eq_right h]
  omega

theorem T_leaf_parity (f : Forest) :
    (leafCount (T f) + leafCount f + forestSize f) % 2 = if f = [] then 0 else 1 := by
  rw [T_leaf_sum]
  split <;> omega

@[simp] theorem M_nc (f : Forest) : forestSize (M f) = forestSize f :=
  Tree.forestSize_m_children f

theorem M_leaf_sum (f : Forest) (hne : f ≠ []) :
    leafCount (M f) + leafCount f = forestSize f + 1 := by
  simpa [M, Tree.forestSize_rList, hne] using T_leaf_sum (RForest f)

theorem M_leaf_parity (f : Forest) (hne : f ≠ []) :
    (leafCount (M f) + leafCount f + forestSize f) % 2 = 1 := by
  rw [M_leaf_sum f hne]
  omega

theorem M_leaf_parity_flip_even (f : Forest) (hne : f ≠ [])
    (heven : Even (forestSize f)) :
    leafCount (M f) % 2 = (leafCount f + 1) % 2 := by
  have h := M_leaf_parity f hne
  rcases heven with ⟨k, hk⟩
  omega

theorem Miterate_ne_nil_of_ne_nil (k : Nat) {f : Forest} (hne : f ≠ []) :
    Miterate k f ≠ [] := by
  induction k generalizing f with
  | zero => exact hne
  | succ k ih => exact ih ((M_nil_iff f).not.mpr hne)

@[simp] theorem Miterate_nc (k : Nat) (f : Forest) : forestSize (Miterate k f) = forestSize f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact (ih (M f)).trans (M_nc f)

theorem Miterate_leaf_parity_even (k : Nat) (f : Forest) (hne : f ≠ [])
    (heven : Even (forestSize f)) :
    leafCount (Miterate k f) % 2 = (leafCount f + k) % 2 := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have hp := ih (M f) ((M_nil_iff f).not.mpr hne) (by rwa [M_nc])
    have hf := M_leaf_parity_flip_even f hne heven
    change leafCount (Miterate k (M f)) % 2 = _
    omega

/-- An odd return forces exactly half the nodes of the rooted tree
formed by adjoining a parent to be leaves. -/
theorem fixed_leaf_count_of_odd {f : Forest} {k : Nat}
    (hne : f ≠ []) (hk : Odd k) (hfix : Miterate k f = f) :
    2 * leafCount f = forestSize f + 1 := by
  obtain ⟨j, rfl⟩ := hk
  have two (g : Forest) (hg : g ≠ []) : leafCount (M (M g)) = leafCount g := by
    have h₁ := M_leaf_sum g hg
    have h₂ := M_leaf_sum (M g) ((M_nil_iff g).not.mpr hg)
    rw [M_nc] at h₂
    omega
  have h (i : Nat) : leafCount (Miterate (2*i+1) f) = leafCount (M f) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show 2 * (i+1) + 1 = 2 + (2*i + 1) by omega]
      unfold Miterate
      rw [Function.iterate_add_apply]
      exact (two _ (Miterate_ne_nil_of_ne_nil _ hne)).trans ih
  have he := h j
  rw [hfix] at he
  have hs := M_leaf_sum f hne
  omega

theorem not_Miterate_fixed_of_even_nc_of_odd {f : Forest} {k : Nat}
    (hne : f ≠ []) (heven : Even (forestSize f)) (hk : Odd k) :
    Miterate k f ≠ f := by
  intro hfix
  have hpar := Miterate_leaf_parity_even k f hne heven
  rw [hfix] at hpar
  rcases hk with ⟨m, hm⟩
  omega

end Forests.Families
