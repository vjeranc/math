import Math.Forests.Descent
import OpenProblems.FixedRTRT.Returns

/-!
# Primitive solutions indexed by the returns of A

We can classify the shapes without deciding which indices return. Take one
orientation of each pair, then close under `m`. On a fixed pair `m` acts
as transpose.
-/

namespace Forests.Tree

/-- The empty forest, a leaf, two leaves, or a bookended forest built from A. -/
def Representative (x : Tree) : Prop :=
  x = leaf ∨ x = node [leaf] ∨ x = orbit2a ∨
    ∃ d : ℕ, rList (A (d+2)) = A (d+2) ∧ x = returnTree d

def Generated (x : Tree) : Prop :=
  ∃ y, Representative y ∧ (x = y ∨ x = m y)

theorem Representative.fixed {x : Tree} (h : Representative x) : PrimFixedM2 x := by
  rcases h with rfl | rfl | rfl | ⟨d, hr, rfl⟩
  · exact PrimFixedM2_leaf
  · exact ⟨prim_singleton_leaf, by simp [FixedM2, rList, leaf]⟩
  · exact ⟨Prim_orbit2a, FixedM2_orbit2a⟩
  · exact returnTree_fixed d hr

private theorem bookend_representative {x core : Tree} (h : PrimFixedM2 x)
    (hne : core ≠ leaf) (hc : x.children = [leaf, core, leaf]) :
    Representative x := by
  cases x with
  | node f =>
    rw [children_node] at hc
    subst f
    obtain ⟨d, hr, he⟩ := core_of_descent 0 core (bookend_core_is_fullPadded h) hne
    exact .inr (.inr (.inr ⟨d, by simpa only [zero_add] using hr, by rw [he, returnTree]⟩))

private theorem representative_or_singleton {x : Tree} (h : PrimFixedM2 x) :
    Representative x ∨ ∃ cs, cs ≠ [] ∧ x = node [node cs] := by
  by_cases he : x = leaf
  · exact .inl (.inl he)
  by_cases ho : x = node [leaf]
  · exact .inl (.inr (.inl ho))
  rcases prim_fixedM2_refined_trichotomy x h he ho with hc | ⟨c, hn, _, hc⟩ | ⟨cs, hn, hc⟩
  · exact .inl (.inr (.inr (.inl (by cases x; simp_all [orbit2a]))))
  · exact .inl (bookend_representative h hn hc)
  · exact .inr ⟨cs, hn, by cases x; simp_all⟩

/-- Both directions are unconditional. Every primitive solution is generated,
and every return gives a genuine primitive solution in each orientation. -/
theorem generated_iff (x : Tree) : Generated x ↔ PrimFixedM2 x := by
  constructor
  · rintro ⟨y, hy, rfl | rfl⟩
    · exact hy.fixed
    · exact PrimFixedM2_m hy.fixed
  · intro h
    rcases representative_or_singleton h with hx | ⟨cs, _, hcs⟩
    · exact ⟨x, hx, .inl rfl⟩
    · rcases representative_or_singleton (PrimFixedM2_m h) with hm | ⟨bs, hb, he⟩
      · exact ⟨m x, hm, .inr h.2.symm⟩
      · rw [hcs] at he
        simp [m, leaf] at he
        exact (hb he.1).elim

theorem no_FC_ge4 (hNR : NoReturn) (n : Nat) (hn : n ≥ 4) (core : Tree) :
    ¬FullPaddedCore n core := by
  suffices ∀ k, ∀ m ≥ 4, ∀ c : Tree, nodeCount c = k → ¬FullPaddedCore m c by
    exact this (nodeCount core) n hn core rfl
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro m hm c hk hFC'
    by_cases hleaf : c = leaf
    · subst hleaf
      have := FullPaddedCore_leaf_palindrome m hFC'
      rcases hNR (m + 1) this with h | h | h | h <;> omega
    · rcases descent_step m c hFC' hleaf with ⟨_, hpal⟩ | ⟨sub, hFCsub, hsize⟩
      · rcases hNR (m + 2) hpal with h | h | h | h <;> omega
      · exact ih (nodeCount sub) (by omega) (m + 1) (by omega) sub rfl hFCsub

theorem FC_3_only_leaf (hNR : NoReturn) (core : Tree)
    (hFC : FullPaddedCore 3 core) : core = leaf := by
  by_contra hne
  rcases descent_step 3 core hFC hne with ⟨_, hpal⟩ | ⟨sub, hFCsub, _⟩
  · rcases hNR 5 hpal with h | h | h | h <;> omega
  · exact no_FC_ge4 hNR 4 (by omega) sub hFCsub

theorem FC_2_nonleaf_shape (hNR : NoReturn) (core : Tree)
    (hFC : FullPaddedCore 2 core) (hne : core ≠ leaf) :
    core = baseCore 2 := by
  rcases descent_step_shape 2 core hFC hne with ⟨hcore, _⟩ | ⟨sub, hsub_ne, hFCsub, _⟩
  · exact hcore
  · exact absurd (FC_3_only_leaf hNR sub hFCsub) hsub_ne

theorem FC_1_nonleaf_shape (hNR : NoReturn) (core : Tree)
    (hFC : FullPaddedCore 1 core) (hne : core ≠ leaf) :
    core = liftCore 1 (baseCore 2) := by
  rcases descent_step_shape 1 core hFC hne with ⟨_, hpal⟩ | ⟨sub, hsub_ne, hFCsub, hcore⟩
  · rcases hNR 3 hpal with h | h | h | h <;> omega
  · rw [hcore, FC_2_nonleaf_shape hNR sub hFCsub hsub_ne]

theorem FC_0_nonleaf_shape (hNR : NoReturn) (core : Tree)
    (hFC : FullPaddedCore 0 core) (hne : core ≠ leaf) :
    core = baseCore 0 ∨ core = liftCore 0 (liftCore 1 (baseCore 2)) := by
  rcases descent_step_shape 0 core hFC hne with ⟨hcore, _⟩ | ⟨sub, hsub_ne, hFCsub, hcore⟩
  · exact Or.inl hcore
  · exact Or.inr (by rw [hcore, FC_1_nonleaf_shape hNR sub hFCsub hsub_ne])

theorem bookend_baseCore0_eq_orbit5a :
    .node [leaf, baseCore 0, leaf] = orbit5a := by
  simp +decide [baseCore, orbit5a, A, W]

theorem bookend_liftCore0_liftCore1_baseCore2_eq_orbit14a :
    .node [leaf, liftCore 0 (liftCore 1 (baseCore 2)), leaf] = orbit14a := by
  simp +decide [baseCore, liftCore, orbit14a, A, W, rList, tList]

theorem bookend_classification (hNR : NoReturn) (x core : Tree)
    (hfix : PrimFixedM2 x) (hcore_ne : core ≠ leaf)
    (hchildren : x.children = [leaf, core, leaf]) :
    x = orbit5a ∨ x = orbit14a := by
  have hx : x = .node [leaf, core, leaf] := by
    cases x
    simp_all [Tree.children]
  have hbook : PrimFixedM2 (.node [leaf, core, leaf]) := by
    simpa [hx] using hfix
  have hFC : FullPaddedCore 0 core := bookend_core_is_fullPadded hbook
  rcases FC_0_nonleaf_shape hNR core hFC hcore_ne with hcore | hcore
  · left
    rw [hx, hcore]
    exact bookend_baseCore0_eq_orbit5a
  · right
    rw [hx, hcore]
    exact bookend_liftCore0_liftCore1_baseCore2_eq_orbit14a

theorem known_nodup : knownPrimFixedM2Trees.Nodup := by
  simp [knownPrimFixedM2Trees, leaf, orbit2a, orbit2b, orbit5a, orbit5b, orbit14a, orbit14b]

theorem known_fixed {x : Tree} (hx : x ∈ knownPrimFixedM2Trees) : PrimFixedM2 x := by
  simp only [knownPrimFixedM2Trees, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PrimFixedM2_leaf
  · exact Representative.fixed (.inr (.inl rfl))
  · exact ⟨Prim_orbit2a, FixedM2_orbit2a⟩
  · exact ⟨Prim_orbit2b, by rw [FixedM2, m_orbit2b, m_orbit2a]⟩
  · exact PrimFixedM2_orbit5a
  · exact PrimFixedM2_orbit5b
  · exact PrimFixedM2_orbit14a
  · exact PrimFixedM2_orbit14b

theorem conditional_classification (hNR : NoReturn) (x : Tree) (h : PrimFixedM2 x) :
    x ∈ knownPrimFixedM2Trees := by
  obtain ⟨y, hy, hx⟩ := (generated_iff x).mpr h
  have hy' : y = leaf ∨ y = node [leaf] ∨ y = orbit2a ∨ y = orbit5a ∨ y = orbit14a := by
    rcases hy with he | ho | ht | ⟨d, hr, rfl⟩
    · exact .inl he
    · exact .inr (.inl ho)
    · exact .inr (.inr (.inl ht))
    · right; right; right
      have hh := hNR _ hr
      have hd : d = 0 ∨ d = 2 := by omega
      rcases hd with rfl | rfl
      · exact .inl bookend_baseCore0_eq_orbit5a
      · exact .inr bookend_liftCore0_liftCore1_baseCore2_eq_orbit14a
  rcases hy' with rfl | rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl <;>
    simp only [knownPrimFixedM2Trees, List.mem_cons, m_leaf, m_orbit2a, m_orbit5a,
      m_orbit14a, true_or, or_true]
  simp [leaf, rList]

theorem conditional_classification' (hNR : NoReturn) (x : Tree) (h : PrimFixedM2 x) :
    x = leaf ∨ x = .node [leaf] ∨
    x = orbit2a ∨ x = orbit2b ∨
    x = orbit5a ∨ x = orbit5b ∨
    x = orbit14a ∨ x = orbit14b := by
  simpa only [knownPrimFixedM2Trees, List.mem_cons, List.not_mem_nil, or_false] using
    conditional_classification hNR x h

theorem noReturn_iff : NoReturn ↔ ∀ k ≥ 5, rList (A k) ≠ A k := by
  constructor
  · intro h k hk he
    have := h k he
    omega
  · intro h k he
    have h3 : rList (A 3) ≠ A 3 := by simp [A, W, rList]
    have : k ≠ 3 := by rintro rfl; exact h3 he
    have : k < 5 := by by_contra! hge; exact h k hge he
    omega

theorem classification_or_noreturn (x : Tree) (h : PrimFixedM2 x) :
    x ∈ knownPrimFixedM2Trees ∨ ∃ n, n ≥ 5 ∧ rList (A n) = A n := by
  by_cases hn : NoReturn
  · exact .inl (conditional_classification hn x h)
  · rw [noReturn_iff] at hn
    push Not at hn
    exact .inr hn

end Forests.Tree
