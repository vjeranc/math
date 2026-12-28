import Math.Forests.Compositions
import Math.Forests.Operations

/-! Three families of forests. Three steps of M act on each by conjugating the composition. -/

namespace Forests.Families

def A : PComp → Forest
  | .single n => L n
  | .cons n q => bar (L n) (A q)

def B : PComp → Forest
  | .single n => L n
  | .cons n q => L (n - 1) ++ wrap (B q)

def C : PComp → Forest
  | .single n => P n
  | .cons n q => P n ++ C q

theorem bar_L (f : Forest) (n : PNat) :
    bar f (L n) = wrap f ++ L (n - 1) := by
  apply T_injective; simp [bar, T_L, P_pos n]

theorem A_snoc (q : PComp) (n : PNat) :
    A (q.snoc n) = bar (A q) (L n) := by
  induction q with
  | single a => rfl
  | cons a q ih => simp [PComp.snoc, A, ih, bar_assoc]

theorem C_snoc (q : PComp) (n : PNat) :
    C (q.snoc n) = C q ++ P n := by
  induction q with
  | single a => rfl
  | cons a q ih => simp [PComp.snoc, C, ih, List.append_assoc]

theorem B_succHead (q : PComp) :
    B (PComp.succHead q) = L 1 ++ B q := by
  cases q with
  | single n => rfl
  | cons n q => simp [PComp.succHead, B]; rw [L_pos n]; rfl

theorem B_cons_one (q : PComp) :
    B (PComp.cons 1 q) = wrap (B q) := by
  simp [B]

theorem B_cons_succ (n : PNat) (q : PComp) :
    B (PComp.cons (n + 1) q) = L n ++ wrap (B q) := by simp [B]

theorem T_L_pos_wrap (n : PNat) (f : Forest) :
    T (L n ++ wrap f) = wrap (T (L (n - 1) ++ wrap f)) := by
  rw [L_pos n]; simp

theorem R_A_rev_eq_B (q : PComp) :
    RForest (A (PComp.rev q)) = B q := by
  induction q with
  | single n => simp [PComp.rev, A, B]
  | cons n q ih =>
    rw [PComp.rev, A_snoc, bar_L, R_append, R_L, R_wrap, ih]; simp [B]

theorem B_ones (n : PNat) :
    B (PComp.ones n) = P n := by
  refine PNat.recOn n rfl ?_
  intro n ih
  simp [PComp.ones, B, P_succ]
  exact ih

theorem T_B_eq_B_conj_rev (q : PComp) :
    T (B q) = B (conj (PComp.rev q)) := by
  induction q with
  | single n => simpa [B, conj, PComp.rev] using (B_ones n).symm
  | cons n q ih =>
    refine PNat.recOn n ?_ ?_
    · simpa [B, conj_snoc_one, B_succHead] using ih
    · intro n ihn
      rw [B_cons_succ, PComp.rev, conj_snoc_succ, B_cons_one]
      have hstep : T (L n ++ wrap (B q)) = wrap (T (B (PComp.cons n q))) := by
        simpa [B] using T_L_pos_wrap n (B q)
      simpa [PComp.rev] using hstep.trans (congrArg wrap ihn)

theorem M_A_eq_B_conj (q : PComp) :
    M (A q) = B (conj q) := by
  have h : RForest (A q) = B (PComp.rev q) := by
    simpa [rev_rev] using R_A_rev_eq_B (PComp.rev q)
  rw [M, h, T_B_eq_B_conj_rev (PComp.rev q), rev_rev]

theorem M_L_wrap (n : Nat) (f : Forest) :
    M (L n ++ wrap f) = P (n + 1) ++ M f := by
  rw [M, R_append, R_L, R_wrap, T_wrap_append]; simp [M, T_L, P_succ]

theorem M_B_eq_C (q : PComp) : M (B q) = C q := by
  induction q with
  | single n => simp [M, B, C, T_L]
  | cons n q ih => simpa [B, C, ih, P_pos n] using M_L_wrap (n - 1) (B q)

theorem M_P_append (n : Nat) (f : Forest) :
    M (P n ++ f) = bar (L n) (M f) := by
  apply T_injective; simp [M, T_bar, T_L, R_P]

theorem M_C_eq_A (q : PComp) : M (C q) = A q := by
  induction q with
  | single n => simp [M, C, A, T_P, R_P]
  | cons n q ih => simpa [C, A, ih] using M_P_append n (C q)

theorem M3_A_eq_A_conj (q : PComp) :
    M (M (M (A q))) = A (conj q) := by
  rw [M_A_eq_B_conj, M_B_eq_C, M_C_eq_A]

theorem M3_B_eq_B_conj (q : PComp) :
    M (M (M (B q))) = B (conj q) := by
  rw [M_B_eq_C, M_C_eq_A, M_A_eq_B_conj]

theorem M3_C_eq_C_conj (q : PComp) :
    M (M (M (C q))) = C (conj q) := by
  rw [M_C_eq_A, M_A_eq_B_conj, M_B_eq_C]

theorem R_C_eq_C_rev (q : PComp) : RForest (C q) = C (PComp.rev q) := by
  induction q <;> simp [C, PComp.rev, C_snoc, *]

theorem T_C_eq_A_rev (q : PComp) : T (C q) = A (PComp.rev q) := by
  rw [← M_C_eq_A, M, R_C_eq_C_rev, rev_rev]

theorem T_A_eq_C_rev (q : PComp) : T (A q) = C (PComp.rev q) := by
  apply T_injective
  rw [T_involutive, T_C_eq_A_rev, rev_rev]

theorem R_B_eq_A_rev (q : PComp) : RForest (B q) = A (PComp.rev q) := by
  rw [← R_A_rev_eq_B, RForest_RForest]

end Forests.Families
