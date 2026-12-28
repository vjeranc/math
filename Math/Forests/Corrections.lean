import Math.Forests.Families

/-! The extra F and G families. The cut word computes the middle transformation of both families. -/

namespace Forests.Families

def FCorrPrefix : Forest :=
  [leaf] ++
    wrap ([leaf] ++ wrap [leaf])

def FCorrSuffix : Forest :=
  wrap ([leaf] ++ wrap [leaf])

def GCorrPrefix : Forest :=
  wrap (wrap [leaf] ++ [leaf])

def GCorrSuffix : Forest :=
  GCorrPrefix ++ [leaf]

def FCorr (q : PComp) : Forest :=
  [leaf] ++
    wrap (FCorrPrefix ++ C (PComp.incLast q) ++ FCorrSuffix)

def GCorr (q : PComp) : Forest :=
  wrap (GCorrPrefix ++ RForest (C (PComp.incLast q)) ++ GCorrSuffix) ++
    [leaf]

@[simp] theorem RForest_FCorrSuffix :
    RForest FCorrSuffix = GCorrPrefix := by
  rfl

@[simp] theorem RForest_FCorrPrefix :
    RForest FCorrPrefix = GCorrSuffix := by
  rfl

@[simp] theorem RForest_GCorrPrefix :
    RForest GCorrPrefix = FCorrSuffix := by
  rfl

@[simp] theorem RForest_GCorrSuffix :
    RForest GCorrSuffix = FCorrPrefix := by
  rfl

theorem RForest_FCorr (q : PComp) :
    RForest (FCorr q) = GCorr q := by
  unfold FCorr GCorr
  rw [R_append, R_wrap, R_append, R_append, RForest_FCorrSuffix, RForest_FCorrPrefix,
    List.append_assoc]
  rfl

theorem RForest_GCorr (q : PComp) : RForest (GCorr q) = FCorr q := by
  rw [← RForest_FCorr, RForest_RForest]

theorem M_FCorr (q : PComp) :
    M (FCorr q) = P 2 ++ M (FCorrPrefix ++ C (PComp.incLast q) ++ FCorrSuffix) :=
  M_L_wrap 1 _

theorem R_FCorrPrefix_C_FCorrSuffix (f : Forest) :
    RForest (FCorrPrefix ++ f ++ FCorrSuffix) =
    GCorrPrefix ++ RForest f ++ GCorrSuffix := by
  simp [RForest_FCorrSuffix, RForest_FCorrPrefix, List.append_assoc]

def E1 (q : PComp) : Forest :=
  wrap (L 1) ++
  wrap (T (C (PComp.rev (PComp.incLast q)) ++ GCorrSuffix)) ++
  (wrap (L 1) ++ L 1)

def E2_inner (q : PComp) : Forest :=
  List.cons (S (List.cons (S (L 2))
    (T (RForest (T (C (PComp.rev (PComp.incLast q)) ++ GCorrSuffix))))))
    (L 1)

theorem M_FCorr_step1 (q : PComp) : M (FCorr q) = E1 q := by
  rw [M, RForest_FCorr, GCorr, R_C_eq_C_rev, E1]
  simp only [GCorrPrefix, L, wrap, S, leaf, Tree.leaf,
    List.cons_append, List.nil_append, T, Tree.tList]

theorem M_FCorr_step2 (q : PComp) : M (E1 q) = wrap (E2_inner q) := by
  simp only [M, E1, E2_inner, L, wrap, S, leaf, Tree.leaf, List.cons_append,
    List.nil_append, RForest, Tree.rList, Tree.r, T, Tree.tList]

def foldOps : List Bool → Forest → Forest
  | [], base => base
  | (false :: rest), base => wrap (foldOps rest base)
  | (true :: rest), base => foldOps rest base ++ [leaf]

@[simp] theorem foldOps_nil (base : Forest) : foldOps [] base = base := rfl
@[simp] theorem foldOps_false (rest : List Bool) (base : Forest) :
    foldOps (false :: rest) base = wrap (foldOps rest base) := rfl
@[simp] theorem foldOps_true (rest : List Bool) (base : Forest) :
    foldOps (true :: rest) base = foldOps rest base ++ [leaf] := rfl

theorem foldOps_append (w1 w2 : List Bool) (base : Forest) :
    foldOps (w1 ++ w2) base = foldOps w1 (foldOps w2 base) := by
  induction w1 with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih]

theorem foldOps_replicate_false (n : Nat) (base : Forest) :
    foldOps (List.replicate n false) base = Nat.iterate wrap n base := by
  induction n <;> simp [List.replicate_succ, Function.iterate_succ_apply', *]

theorem foldOps_replicate_true (n : Nat) (base : Forest) :
    foldOps (List.replicate n true) base = base ++ L n := by
  induction n <;> simp [List.replicate_succ, *]

theorem R_foldOps_replicate_false (n : Nat) (f : Forest) :
    RForest (Nat.iterate wrap n f) = Nat.iterate wrap n (RForest f) := by
  induction n <;> simp [Function.iterate_succ_apply', *]

theorem R_cons_leaf (f : Forest) : RForest (leaf :: f) = RForest f ++ [leaf] := rfl

theorem T_L_append_wrap (k : Nat) (f : Forest) :
    T (L k ++ wrap f) = Nat.iterate wrap k (leaf :: T f) := by
  induction k <;> simp [Function.iterate_succ_apply', *]

theorem RT2_GCorrSuffix_eq :
    RForest (T (RForest (T GCorrSuffix))) = wrap (T FCorrSuffix) := by
  simp only [GCorrSuffix, GCorrPrefix, FCorrSuffix, wrap, S, leaf, Tree.leaf,
    List.cons_append, List.nil_append, RForest, Tree.rList, Tree.r, T, Tree.tList]

private theorem T_P_append (n : PNat) (f : Forest) :
    T (P n ++ f) = wrap (T f) ++ L n.natPred := by
  rw [P_pos, T_wrap_append, T_P]
  rfl

/-- Each column contributes one append and a run of wraps to the word. -/
private theorem RT2_P_append (n : PNat) (f : Forest) :
    RForest (T (RForest (T (P n ++ f)))) =
      foldOps (List.replicate n.natPred false ++ [true]) (RForest (T (RForest (T f)))) := by
  rw [T_P_append, R_append, R_L, R_wrap, T_L_append_wrap, R_foldOps_replicate_false,
    R_cons_leaf, foldOps_append, foldOps_replicate_false]
  rfl

theorem RT2_C_GCorrSuffix (q : PComp) :
    RForest (T (RForest (T (C q ++ GCorrSuffix)))) =
    foldOps (cuts q ++ [true]) (RForest (T (RForest (T GCorrSuffix)))) := by
  induction q with
  | single n => exact RT2_P_append n _
  | cons n q ih =>
    rw [C, List.append_assoc, RT2_P_append, ih, ← foldOps_append]
    simp [cuts]

theorem wrap_T_C_FCorrSuffix (q : PComp) :
    wrap (T (C q ++ FCorrSuffix)) =
    foldOps ([false] ++ List.map not (cuts q)) (wrap (T FCorrSuffix)) := by
  induction q with
  | single n => simp [C, cuts, T_P_append, foldOps_replicate_true]
  | cons n q ih =>
    rw [C, List.append_assoc, T_P_append, ih]
    simp [cuts, foldOps_append, foldOps_replicate_true]

theorem RT2_word_eq (q : PComp) :
    cuts (PComp.rev (PComp.incLast q)) ++ [true] =
    [false] ++ List.map not (cuts (PComp.incLast (conj q))) := by
  simp [cuts_rev, cuts_incLast, cuts_conj, revCompl, Function.comp_def]

theorem RT2_key (q : PComp) :
    RForest (T (RForest (T (C (PComp.rev (PComp.incLast q)) ++ GCorrSuffix)))) =
    wrap (T (C (PComp.incLast (conj q)) ++ FCorrSuffix)) := by
  rw [RT2_C_GCorrSuffix, RT2_GCorrSuffix_eq, wrap_T_C_FCorrSuffix, RT2_word_eq]

theorem M_FCorr_step3 (q : PComp) : M (wrap (E2_inner q)) = FCorr (conj q) := by
  simp only [M, E2_inner, FCorr, FCorrPrefix, L, wrap, S, leaf, Tree.leaf,
    List.cons_append, List.nil_append, RForest, Tree.rList, Tree.r, T, Tree.tList]
  have h := RT2_key q
  unfold RForest T at h
  rw [h]
  simp only [FCorrSuffix, wrap, S, leaf, Tree.leaf, List.cons_append,
    List.nil_append, Tree.tList, Tree.tList_involutive]

theorem M3_FCorr (q : PComp) : M (M (M (FCorr q))) = FCorr (conj q) := by
  rw [M_FCorr_step1, M_FCorr_step2, M_FCorr_step3]

theorem M3_GCorr (q : PComp) : M (M (M (GCorr q))) = GCorr (conj q) := by
  have h := congrArg RForest (M3_FCorr (conj q))
  rw [conj_involutive, R_M_eq_Minv_R, R_M_eq_Minv_R, R_M_eq_Minv_R,
    RForest_FCorr, RForest_FCorr] at h
  rw [← h, M_Minv, M_Minv, M_Minv]

theorem M3_FCorr_of_selfconj (q : PComp) (hq : conj q = q) :
    M (M (M (FCorr q))) = FCorr q := by
  rw [M3_FCorr, hq]

theorem M3_GCorr_of_selfconj (q : PComp) (hq : conj q = q) :
    M (M (M (GCorr q))) = GCorr q := by
  rw [M3_GCorr, hq]

theorem M3_of_phase_chain {α : Type} (X X1 X2 : α → Forest) (σ : α → α)
    (h0 : ∀ a, M (X a) = X1 a)
    (h1 : ∀ a, M (X1 a) = X2 a)
    (h2 : ∀ a, M (X2 a) = X (σ a)) :
    ∀ a, M (M (M (X a))) = X (σ a) := by
  intro a
  rw [h0, h1, h2]

end Forests.Families
