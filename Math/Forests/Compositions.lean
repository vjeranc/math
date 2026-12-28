import Mathlib

/-! Positive compositions, their cut words and reverse-complement conjugation. -/

namespace Forests.Families

inductive PComp where
  | single : PNat → PComp
  | cons : PNat → PComp → PComp

namespace PComp

def snoc : PComp → PNat → PComp
  | .single a, n => .cons a (.single n)
  | .cons a q, n => .cons a (snoc q n)

def ones (n : PNat) : PComp :=
  PNat.recOn n (.single 1) (fun _ ih => .cons 1 ih)

def incLast : PComp → PComp
  | .single n => .single (n + 1)
  | .cons n q => .cons n (incLast q)

def appendOnes : PComp → Nat → PComp
  | q, 0 => q
  | q, n + 1 => appendOnes (q.snoc 1) n

def rev : PComp → PComp
  | .single n => .single n
  | .cons n q => (rev q).snoc n

def succHead : PComp → PComp
  | .single n => .single (n + 1)
  | .cons n q => .cons (n + 1) q

end PComp

def conj : PComp → PComp
  | .single n => PComp.ones n
  | .cons n q => PComp.appendOnes (PComp.incLast (conj q)) n.natPred

def cuts : PComp → List Bool
  | .single n => List.replicate n.natPred false
  | .cons n q => List.replicate n.natPred false ++ true :: cuts q

def revCompl (bs : List Bool) : List Bool := bs.reverse.map not

def fromCuts : List Bool → PComp
  | [] => .single 1
  | false :: bs => PComp.succHead (fromCuts bs)
  | true :: bs => PComp.cons 1 (fromCuts bs)

@[simp] theorem natPred_one : (1 : PNat).natPred = 0 := rfl

theorem natPred_succ (n : PNat) : (n + 1).natPred = n.natPred + 1 := by
  simp [PNat.natPred, PNat.add_coe]
  exact (Nat.succ_pred_eq_of_pos n.2).symm

theorem replicate_natPred_succ (n : PNat) (a : α) :
    List.replicate (n + 1).natPred a = a :: List.replicate n.natPred a := by
  rw [natPred_succ]; rfl

theorem cuts_ones_step (n : PNat) : cuts (PComp.ones (n + 1)) = true :: cuts (PComp.ones n) := by
  simp [PComp.ones, cuts]

theorem cuts_ones (n : PNat) : cuts (PComp.ones n) = List.replicate n.natPred true := by
  refine PNat.recOn n rfl ?_
  intro n ih
  rw [cuts_ones_step, ih, natPred_succ]; rfl

theorem cuts_incLast (q : PComp) : cuts (PComp.incLast q) = cuts q ++ [false] := by
  induction q with
  | single n =>
    show List.replicate (n + 1).natPred false = List.replicate n.natPred false ++ [false]
    rw [natPred_succ, List.replicate_add]; rfl
  | cons n q ih => simp [PComp.incLast, cuts, ih, List.append_assoc]

theorem cuts_snoc_one (q : PComp) : cuts (q.snoc 1) = cuts q ++ [true] := by
  induction q with
  | single n => rfl
  | cons n q ih => simp [PComp.snoc, cuts, ih, List.append_assoc]

theorem cuts_appendOnes (q : PComp) (m : Nat) :
    cuts (PComp.appendOnes q m) = cuts q ++ List.replicate m true := by
  induction m generalizing q with
  | zero => simp [PComp.appendOnes]
  | succ m ih =>
    rw [PComp.appendOnes, ih, cuts_snoc_one]
    simp [List.append_assoc, List.replicate_succ]

theorem cuts_conj (q : PComp) : cuts (conj q) = revCompl (cuts q) := by
  induction q with
  | single n =>
    rw [conj, cuts_ones]; simp [revCompl, cuts]
  | cons n q ih =>
    rw [conj, cuts_appendOnes, cuts_incLast, ih]
    simp [cuts, revCompl, List.reverse_append, List.map_append, List.append_assoc]

theorem cuts_succHead (q : PComp) : cuts (PComp.succHead q) = false :: cuts q := by
  cases q with
  | single n => exact replicate_natPred_succ n false
  | cons n q =>
    show List.replicate (n + 1).natPred false ++ true :: cuts q =
         false :: (List.replicate n.natPred false ++ true :: cuts q)
    rw [replicate_natPred_succ]; rfl

theorem fromCuts_replicate_false (n : PNat) :
    fromCuts (List.replicate n.natPred false) = PComp.single n := by
  refine PNat.recOn n rfl ?_
  intro n ih
  rw [replicate_natPred_succ]; simp [fromCuts, ih, PComp.succHead]

theorem fromCuts_false_run_true (n : PNat) (bs : List Bool) :
    fromCuts (List.replicate n.natPred false ++ true :: bs) = PComp.cons n (fromCuts bs) := by
  refine PNat.recOn n (by simp [fromCuts]) ?_
  intro n ih
  rw [replicate_natPred_succ]; simp [fromCuts, ih, PComp.succHead]

theorem cuts_fromCuts (bs : List Bool) : cuts (fromCuts bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [fromCuts, cuts_succHead, cuts, ih]

theorem fromCuts_cuts (q : PComp) : fromCuts (cuts q) = q := by
  induction q with
  | single n => simpa [cuts] using fromCuts_replicate_false n
  | cons n q ih => simpa [cuts, ih] using fromCuts_false_run_true n (cuts q)

theorem conj_eq_fromCuts_revCompl_cuts (q : PComp) :
    conj q = fromCuts (revCompl (cuts q)) := by
  rw [← cuts_conj, fromCuts_cuts]

@[simp] theorem rev_cons (n : PNat) (q : PComp) :
    PComp.rev (PComp.cons n q) = (PComp.rev q).snoc n := rfl

@[simp] theorem rev_snoc (q : PComp) (n : PNat) :
    PComp.rev (q.snoc n) = PComp.cons n (PComp.rev q) := by
  induction q with
  | single a => rfl
  | cons a q ih => simp [PComp.snoc, PComp.rev, ih]

@[simp] theorem rev_rev (q : PComp) : PComp.rev (PComp.rev q) = q := by
  induction q with
  | single n => rfl
  | cons n q ih => simp [ih]

theorem succHead_snoc_one (q : PComp) :
    PComp.snoc (PComp.succHead q) 1 = PComp.succHead (PComp.snoc q 1) := by
  cases q <;> rfl

theorem incLast_succHead (q : PComp) :
    PComp.incLast (PComp.succHead q) = PComp.succHead (PComp.incLast q) := by
  cases q <;> rfl

theorem appendOnes_succHead (q : PComp) (m : Nat) :
    PComp.appendOnes (PComp.succHead q) m = PComp.succHead (PComp.appendOnes q m) := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih => rw [PComp.appendOnes, PComp.appendOnes, succHead_snoc_one, ih]

theorem appendOnes_cons (a : PNat) (q : PComp) (m : Nat) :
    PComp.appendOnes (PComp.cons a q) m = PComp.cons a (PComp.appendOnes q m) := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih => rw [PComp.appendOnes, PComp.appendOnes]; simp [PComp.snoc, ih]

theorem appendOnes_one (n : PNat) :
    PComp.appendOnes (PComp.ones 1) n.natPred = PComp.ones n := by
  refine PNat.recOn n rfl ?_
  intro n ih
  rw [natPred_succ]
  simp [PComp.appendOnes, PComp.ones, PComp.snoc, appendOnes_cons]
  simpa [PComp.ones] using ih

theorem incLast_ones_succ (n : PNat) :
    PComp.incLast (PComp.ones (n + 1)) = PComp.cons 1 (PComp.incLast (PComp.ones n)) := by
  simp [PComp.ones, PComp.incLast]

theorem conj_snoc_one (q : PComp) :
    conj (q.snoc 1) = PComp.succHead (conj q) := by
  induction q with
  | single n =>
    rw [PComp.snoc, conj, conj]
    simpa only [conj, PComp.incLast] using!
      (appendOnes_succHead (PComp.ones 1) n.natPred).trans
        (congrArg PComp.succHead (appendOnes_one n))
  | cons n q ih =>
    rw [PComp.snoc, conj, ih, incLast_succHead, appendOnes_succHead]; simp [conj]

theorem conj_snoc_succ (q : PComp) (n : PNat) :
    conj (q.snoc (n + 1)) = PComp.cons 1 (conj (q.snoc n)) := by
  induction q with
  | single a =>
    rw [PComp.snoc, conj, conj, incLast_ones_succ, appendOnes_cons, PComp.snoc, conj]
    simp [conj]
  | cons a q ih =>
    rw [PComp.snoc, conj, ih, PComp.incLast, appendOnes_cons, PComp.snoc, conj]

theorem revCompl_append_false (bs : List Bool) :
    revCompl (bs ++ [false]) = [true] ++ revCompl bs := by
  simp [revCompl, List.reverse_append]

theorem conj_incLast (q : PComp) : conj (PComp.incLast q) = PComp.cons 1 (conj q) := by
  rw [conj_eq_fromCuts_revCompl_cuts, conj_eq_fromCuts_revCompl_cuts,
      cuts_incLast, revCompl_append_false]
  simp [fromCuts]

theorem cuts_snoc (q : PComp) (n : PNat) :
    cuts (q.snoc n) = cuts q ++ [true] ++ List.replicate n.natPred false := by
  induction q <;> simp [PComp.snoc, cuts, *, List.append_assoc]

theorem cuts_rev (q : PComp) : cuts (PComp.rev q) = (cuts q).reverse := by
  induction q <;> simp [PComp.rev, cuts, cuts_snoc, *, List.append_assoc]

theorem conj_involutive (q : PComp) : conj (conj q) = q := by
  have he : cuts (conj (conj q)) = cuts q := by
    simp [cuts_conj, revCompl, Function.comp_def]
  simpa only [fromCuts_cuts] using congrArg fromCuts he

end Forests.Families
