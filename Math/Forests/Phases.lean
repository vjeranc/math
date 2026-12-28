import Math.Forests.Corrections

/-! Explicit three-step orbits for the F, G, J and K families. -/

namespace Forests.Families

def RectC : Nat → Forest
  | 0 => []
  | n + 1 => RectC n ++ P 2

def RectA : Nat → Forest
  | 0 => []
  | n + 1 => bar (RectA n) (L 2)

def JCorrInnerPrefix : Forest :=
  wrap ([leaf] ++ wrap [leaf] ++ [leaf])

def JCorrInnerSuffix : Forest :=
  wrap (wrap [leaf] ++ [leaf]) ++
    wrap [leaf]

def KCorrInnerPrefix : Forest :=
  wrap [leaf] ++
    wrap ([leaf] ++ wrap [leaf])

def KCorrInnerSuffix : Forest :=
  wrap ([leaf] ++ wrap [leaf] ++ [leaf])

def JCorr (t : Nat) : Forest :=
  wrap [leaf] ++
    wrap (JCorrInnerPrefix ++ RectC t ++ JCorrInnerSuffix) ++
    [leaf]

def KCorr (t : Nat) : Forest :=
  [leaf] ++
    wrap (KCorrInnerPrefix ++ RectC t ++ KCorrInnerSuffix) ++
    wrap [leaf]

def FCorrPhase1BarLeft : Forest :=
  wrap [leaf] ++ wrap [leaf] ++ [leaf]

def FCorrPhase1Right : Forest :=
  wrap [leaf] ++ [leaf]

def GCorrPhase1BarPref : Forest :=
  [leaf] ++ wrap ([leaf] ++ [leaf])

def GCorrPhase1BarSuff : Forest :=
  wrap ([leaf] ++ wrap ([leaf] ++ [leaf]))

def FCorrPhase1 (q : PComp) : Forest :=
  wrap [leaf] ++
    wrap (bar FCorrPhase1BarLeft (A (PComp.incLast q))) ++
    FCorrPhase1Right

def GCorrPhase1 (q : PComp) : Forest :=
  wrap ([leaf] ++
    bar (bar GCorrPhase1BarPref (A (PComp.rev (PComp.incLast q)))) GCorrPhase1BarSuff)

def JCorrPhase1 (t : Nat) : Forest :=
  wrap (wrap ([leaf] ++ [leaf]) ++
    bar
      ([leaf] ++
        wrap (wrap [leaf] ++ [leaf]))
      (bar (RectA t) GCorrPhase1BarSuff) ++
    [leaf])

def KCorrPhase1 (t : Nat) : Forest :=
  bar
    (wrap [leaf] ++
      wrap
        (bar
          (wrap ([leaf] ++ [leaf]) ++
            wrap [leaf] ++
            [leaf])
          (RectA t)) ++
      wrap (wrap [leaf] ++ [leaf]))
    ([leaf] ++ [leaf])

def FCorrPhase2 (q : PComp) : Forest := M (FCorrPhase1 q)
def GCorrPhase2 (q : PComp) : Forest := M (GCorrPhase1 q)
def JCorrPhase2 (t : Nat) : Forest := RForest (KCorrPhase1 t)
def KCorrPhase2 (t : Nat) : Forest := RForest (JCorrPhase1 t)

@[simp] theorem R_JCorrPhase1 (t : Nat) :
    RForest (JCorrPhase1 t) = KCorrPhase2 t := by
  rfl

@[simp] theorem R_KCorrPhase1 (t : Nat) :
    RForest (KCorrPhase1 t) = JCorrPhase2 t := by
  rfl

theorem RectC_comm (t : Nat) : P 2 ++ RectC t = RectC t ++ P 2 := by
  induction t with
  | zero => simp [RectC]
  | succ t ih =>
      simp only [RectC]
      rw [← List.append_assoc, ih, List.append_assoc]

theorem R_RectC (t : Nat) : RForest (RectC t) = RectC t := by
  induction t with
  | zero => simp [RectC, RForest]
  | succ t ih =>
      simp only [RectC, R_append, R_P, ih]
      exact RectC_comm t

@[simp] theorem RForest_JCorrInnerSuffix :
    RForest JCorrInnerSuffix = KCorrInnerPrefix := by rfl

@[simp] theorem RForest_JCorrInnerPrefix :
    RForest JCorrInnerPrefix = KCorrInnerSuffix := by rfl

@[simp] theorem RForest_KCorrInnerPrefix :
    RForest KCorrInnerPrefix = JCorrInnerSuffix := by rfl

@[simp] theorem RForest_KCorrInnerSuffix :
    RForest KCorrInnerSuffix = JCorrInnerPrefix := by rfl

theorem R_JCorrInner (t : Nat) :
    RForest (JCorrInnerPrefix ++ RectC t ++ JCorrInnerSuffix) =
    KCorrInnerPrefix ++ RectC t ++ KCorrInnerSuffix := by
  simp [R_RectC, List.append_assoc]

theorem RForest_JCorr (t : Nat) : RForest (JCorr t) = KCorr t := by
  unfold JCorr KCorr
  rw [R_append, R_append, R_wrap, R_wrap, R_JCorrInner, List.append_assoc]
  rfl

theorem RForest_KCorr (t : Nat) : RForest (KCorr t) = JCorr t := by
  rw [← RForest_JCorr, RForest_RForest]

private theorem T_RectA (t : Nat) : T (RectA t) = RectC t := by
  induction t with
  | zero => exact T_nil
  | succ t ih => rw [RectA, T_bar, T_L, ih, RectC_comm, RectC]

theorem M_FCorr_phase0_to_phase1 (q : PComp) :
    M (FCorr q) = FCorrPhase1 q := by
  rw [M_FCorr_step1, FCorrPhase1]
  unfold E1 FCorrPhase1BarLeft FCorrPhase1Right bar
  rw [T_A_eq_C_rev]
  simp only [GCorrSuffix, GCorrPrefix, L, wrap, S, leaf, Tree.leaf,
    List.cons_append, List.nil_append, T, Tree.tList]

theorem M_GCorr_phase0_to_phase1 (q : PComp) :
    M (GCorr q) = GCorrPhase1 q := by
  rw [M, RForest_GCorr]
  unfold GCorrPhase1 GCorrPhase1BarPref GCorrPhase1BarSuff
  simp only [bar, T_involutive, T_A_eq_C_rev, rev_rev]
  simp only [FCorr, FCorrPrefix, FCorrSuffix, wrap, S, leaf, Tree.leaf,
    List.cons_append, List.nil_append, T, Tree.tList]

theorem M_JCorr_phase0_to_phase1 (t : Nat) :
    M (JCorr t) = JCorrPhase1 t := by
  rw [M, RForest_JCorr]
  simp only [JCorrPhase1, bar, T_involutive, T_RectA]
  simp only [KCorr, KCorrInnerPrefix, KCorrInnerSuffix, GCorrPhase1BarSuff, wrap, S,
    leaf, Tree.leaf, List.cons_append, List.nil_append, T, Tree.tList]

theorem M_KCorr_phase0_to_phase1 (t : Nat) :
    M (KCorr t) = KCorrPhase1 t := by
  rw [M, RForest_KCorr]
  simp only [KCorrPhase1, bar, T_RectA]
  simp only [JCorr, JCorrInnerPrefix, JCorrInnerSuffix, wrap, S, leaf, Tree.leaf,
    List.cons_append, List.nil_append, T, Tree.tList, Tree.tList_involutive]

private theorem middle_eq (t : Nat) :
    leaf :: T (RForest (T (RectC t ++ KCorrInnerSuffix))) =
      RForest (T (RectC t ++ JCorrInnerSuffix)) := by
  induction t with
  | zero =>
    simp only [RectC, KCorrInnerSuffix, JCorrInnerSuffix, wrap, S, leaf, Tree.leaf,
      List.cons_append, List.nil_append, RForest, Tree.rList, Tree.r, T, Tree.tList]
  | succ t ih =>
    rw [RectC, ← RectC_comm, List.append_assoc, List.append_assoc]
    simp only [P, wrap, S, List.cons_append, List.nil_append, RForest, Tree.rList, Tree.r,
      T, Tree.tList]
    simp only [leaf, Tree.leaf, RForest, T] at ih
    rw [ih]

theorem MM_JCorr_eq_R_KCorrPhase1 (t : Nat) :
    M (M (JCorr t)) = RForest (KCorrPhase1 t) := by
  rw [← M_KCorr_phase0_to_phase1, M, M, M, RForest_JCorr, RForest_KCorr]
  simp only [JCorr, KCorr, JCorrInnerPrefix, JCorrInnerSuffix, KCorrInnerPrefix,
    KCorrInnerSuffix, wrap, S, leaf, Tree.leaf, List.cons_append, List.nil_append,
    RForest, Tree.rList, Tree.r, T, Tree.tList]
  have h := middle_eq t
  simp only [KCorrInnerSuffix, JCorrInnerSuffix, wrap, S, leaf, Tree.leaf, RForest, T,
    List.cons_append, List.nil_append] at h
  rw [h]

theorem MM_KCorr_eq_R_JCorrPhase1 (t : Nat) :
    M (M (KCorr t)) = RForest (JCorrPhase1 t) := by
  have h := congrArg T (MM_JCorr_eq_R_KCorrPhase1 t)
  rw [← M_KCorr_phase0_to_phase1, M, M, M, RForest_JCorr, RForest_KCorr] at h
  simp only [T_involutive] at h
  rw [← M_JCorr_phase0_to_phase1, M, M, M, RForest_JCorr, RForest_KCorr]
  exact h.symm

theorem M_FCorr_phase1_to_phase2 (q : PComp) :
    M (FCorrPhase1 q) = FCorrPhase2 q := by
  rfl

theorem M_GCorr_phase1_to_phase2 (q : PComp) :
    M (GCorrPhase1 q) = GCorrPhase2 q := by
  rfl

theorem M_JCorr_phase1_to_phase2 (t : Nat) :
    M (JCorrPhase1 t) = JCorrPhase2 t := by
  rw [← M_JCorr_phase0_to_phase1 t]
  unfold JCorrPhase2
  exact MM_JCorr_eq_R_KCorrPhase1 t

theorem M_KCorr_phase1_to_phase2 (t : Nat) :
    M (KCorrPhase1 t) = KCorrPhase2 t := by
  rw [← M_KCorr_phase0_to_phase1 t]
  unfold KCorrPhase2
  exact MM_KCorr_eq_R_JCorrPhase1 t

theorem M_FCorr_phase2_to_phase0 (q : PComp) :
    M (FCorrPhase2 q) = FCorr (conj q) := by
  unfold FCorrPhase2
  rw [← M_FCorr_phase0_to_phase1 q]
  exact M3_FCorr q

theorem M_GCorr_phase2_to_phase0 (q : PComp) :
    M (GCorrPhase2 q) = GCorr (conj q) := by
  unfold GCorrPhase2
  rw [← M_GCorr_phase0_to_phase1 q]
  exact M3_GCorr q

theorem M_JCorr_phase2_to_phase0 (t : Nat) :
    M (JCorrPhase2 t) = JCorr t := by
  show M (RForest (KCorrPhase1 t)) = JCorr t
  simp only [M, RForest_RForest]
  rw [show KCorrPhase1 t = M (KCorr t) from (M_KCorr_phase0_to_phase1 t).symm]
  simp only [M, T_involutive]
  exact RForest_KCorr t

theorem M_KCorr_phase2_to_phase0 (t : Nat) :
    M (KCorrPhase2 t) = KCorr t := by
  show M (RForest (JCorrPhase1 t)) = KCorr t
  simp only [M, RForest_RForest]
  rw [show JCorrPhase1 t = M (JCorr t) from (M_JCorr_phase0_to_phase1 t).symm]
  simp only [M, T_involutive]
  exact RForest_JCorr t

theorem M3_FCorr_viaFormulaPhases (q : PComp) :
    M (M (M (FCorr q))) = FCorr (conj q) := by
  simpa using
    M3_of_phase_chain FCorr FCorrPhase1 FCorrPhase2 conj
      M_FCorr_phase0_to_phase1
      M_FCorr_phase1_to_phase2
      M_FCorr_phase2_to_phase0 q

theorem M3_GCorr_viaFormulaPhases (q : PComp) :
    M (M (M (GCorr q))) = GCorr (conj q) := by
  simpa using
    M3_of_phase_chain GCorr GCorrPhase1 GCorrPhase2 conj
      M_GCorr_phase0_to_phase1
      M_GCorr_phase1_to_phase2
      M_GCorr_phase2_to_phase0 q

theorem M3_JCorr_viaFormulaPhases (t : Nat) :
    M (M (M (JCorr t))) = JCorr t := by
  simpa using
    M3_of_phase_chain JCorr JCorrPhase1 JCorrPhase2 id
      M_JCorr_phase0_to_phase1
      M_JCorr_phase1_to_phase2
      M_JCorr_phase2_to_phase0 t

theorem M3_KCorr_viaFormulaPhases (t : Nat) :
    M (M (M (KCorr t))) = KCorr t := by
  simpa using
    M3_of_phase_chain KCorr KCorrPhase1 KCorrPhase2 id
      M_KCorr_phase0_to_phase1
      M_KCorr_phase1_to_phase2
      M_KCorr_phase2_to_phase0 t

end Forests.Families
