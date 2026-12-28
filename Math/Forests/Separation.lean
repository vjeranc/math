import Math.Forests.Corrections

/-! The additional F and G families are disjoint from each of A, B and C.
A nonfinal internal root distinguishes F from the B family. The C family
has at most one child per root. Reflection transfers the exclusions to G. -/

namespace Forests.Families

theorem FCorr_len (q : PComp) : (FCorr q).length = 2 := rfl
theorem GCorr_len (q : PComp) : (GCorr q).length = 2 := rfl

theorem L_len (n : Nat) : (L n).length = n := by
  induction n <;> simp [*]

theorem P_len : ∀ n : Nat, (P n).length = if n = 0 then 0 else 1
  | 0 => rfl
  | _ + 1 => rfl

theorem C_len_pos (q : PComp) : 0 < (C q).length := by
  cases q with
  | single n => simp [C, P_len, n.ne_zero]
  | cons n q => simp [C, P_len, n.ne_zero]

theorem FCorr_head (q : PComp) :
    ∃ f, FCorr q = [leaf, S f] ∧ f ≠ [] :=
  ⟨FCorrPrefix ++ C q.incLast ++ FCorrSuffix, rfl, List.cons_ne_nil _ _⟩

theorem GCorr_head (q : PComp) :
    ∃ f, GCorr q = [S f, leaf] ∧ f ≠ [] :=
  ⟨GCorrPrefix ++ RForest (C q.incLast) ++ GCorrSuffix, rfl, List.cons_ne_nil _ _⟩

theorem A_single_eq_L (n : PNat) : A (.single n) = L n := rfl

theorem A_cons_head_ne_leaf (n : PNat) (q : PComp) :
    ∀ t rest, A (.cons n q) = t :: rest → t ≠ leaf := by
  intro t rest h
  rw [A, bar, T_A_eq_C_rev, T_L] at h
  have hp := C_len_pos q.rev
  cases e : C q.rev with
  | nil => simp [e] at hp
  | cons u us =>
    cases u with
    | node a =>
      rw [e, List.cons_append, show T (.node a :: (us ++ P ↑n)) = _ from
        T_cons_node a (us ++ P ↑n)] at h
      rw [← (List.cons.inj h).1]
      simp [S, leaf, Tree.leaf, P_pos n, wrap]

theorem B_single_eq_L (n : PNat) : B (.single n) = L n := rfl

theorem B_len (q : PComp) : (B q).length ≥ 1 := by
  cases q with
  | single n => rw [B, L_len]; exact n.2
  | cons n q => simp [B, wrap]

theorem FCorrInner_len_ge (q : PComp) :
    (FCorrPrefix ++ C q.incLast ++ FCorrSuffix).length ≥ 4 := by
  simp only [List.length_append, show FCorrPrefix.length = 2 from rfl,
    show FCorrSuffix.length = 1 from rfl]
  have := C_len_pos q.incLast
  omega

theorem GCorrInner_len_ge (q : PComp) :
    (GCorrPrefix ++ RForest (C q.incLast) ++ GCorrSuffix).length ≥ 4 := by
  have h := C_len_pos q.incLast.rev
  rw [R_C_eq_C_rev, List.length_append, List.length_append,
    show GCorrPrefix.length = 1 from rfl, show GCorrSuffix.length = 2 from rfl]
  omega

theorem P_inner_len_le_one (n : PNat) :
    ∀ f, P n = [S f] → f.length ≤ 1 := by
  intro f h
  rw [P_pos] at h
  have hf : P (n - 1) = f := Tree.node.inj (List.cons.inj h).1
  rw [← hf, P_len]
  split <;> decide

private theorem FCorr_ne_L (q : PComp) (n : Nat) : FCorr q ≠ L n := by
  intro h
  have e := congrArg List.length h
  rw [FCorr_len, L_len] at e
  subst n
  obtain ⟨f, hf, hne⟩ := FCorr_head q
  rw [hf] at h
  exact hne (Tree.node.inj (List.cons.inj (List.cons.inj h).2).1)

theorem FCorr_ne_A (q q' : PComp) : FCorr q ≠ A q' := by
  cases q' with
  | single n => exact FCorr_ne_L q n
  | cons n p =>
    intro h
    obtain ⟨f, hf, _⟩ := FCorr_head q
    exact A_cons_head_ne_leaf n p _ _ (h.symm.trans hf) rfl

/-- Except for the final tree, every tree in B is a leaf. We only need
this for the second tree of a forest with at least three roots. -/
private theorem B_second (q : PComp) (h : 3 ≤ (B q).length) :
    (B q)[1]? = some leaf := by
  cases q with
  | single n =>
    rw [B, L_len] at h
    rw [B, show (n : Nat) = n - 2 + 2 by omega]
    rfl
  | cons n q =>
    rw [B, List.length_append, L_len, show (wrap (B q)).length = 1 from rfl] at h
    rw [B, show (n : Nat) - 1 = n - 3 + 2 by omega]
    rfl

theorem FCorr_ne_B (q q' : PComp) : FCorr q ≠ B q' := by
  cases q' with
  | single n => exact FCorr_ne_L q n
  | cons n p =>
    intro h
    have e := congrArg List.length h
    rw [FCorr_len, B, List.length_append, L_len, show (wrap (B p)).length = 1 from rfl] at e
    rw [B, show (n : Nat) - 1 = 1 by omega] at h
    have hi : FCorrPrefix ++ C q.incLast ++ FCorrSuffix = B p :=
      Tree.node.inj (List.cons.inj (List.cons.inj h).2).1
    have he := B_second p (by rw [← hi]; exact le_trans (by decide) (FCorrInner_len_ge q))
    rw [← hi] at he
    change some (S (leaf :: wrap [leaf])) = some (S []) at he
    exact List.cons_ne_nil _ _ (Tree.node.inj (Option.some.inj he))

private theorem C_unary (q : PComp) (f : Forest) (h : S f ∈ C q) :
    f.length ≤ 1 := by
  induction q with
  | single n =>
    rw [C, P_pos, wrap, List.mem_singleton] at h
    exact P_inner_len_le_one n f (by rw [P_pos, h])
  | cons n p ih =>
    rw [C, List.mem_append] at h
    rcases h with h | h
    · rw [P_pos, wrap, List.mem_singleton] at h
      exact P_inner_len_le_one n f (by rw [P_pos, h])
    exact ih h

theorem FCorr_ne_C (q q' : PComp) : FCorr q ≠ C q' := by
  intro h
  have h₁ := C_unary q' (FCorrPrefix ++ C q.incLast ++ FCorrSuffix) (by
    rw [← h]
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  have h₄ := FCorrInner_len_ge q
  omega

theorem GCorr_ne_A (q q' : PComp) : GCorr q ≠ A q' := by
  intro h
  apply FCorr_ne_B q q'.rev
  rw [← RForest_GCorr, h, ← R_A_rev_eq_B, rev_rev]

theorem GCorr_ne_B (q q' : PComp) : GCorr q ≠ B q' := by
  intro h
  apply FCorr_ne_A q q'.rev
  rw [← RForest_GCorr, h, R_B_eq_A_rev]

theorem GCorr_ne_C (q q' : PComp) : GCorr q ≠ C q' := by
  intro h
  apply FCorr_ne_C q q'.rev
  rw [← RForest_GCorr, h, R_C_eq_C_rev]

end Forests.Families
