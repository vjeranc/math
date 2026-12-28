import Math.Forests.Tree

/-! Forest notation for the common tree transformations. The operation M acts on the children of a node. -/

namespace Forests.Families

abbrev S := Tree.node
abbrev leaf := Tree.leaf
abbrev wrap (f : Forest) : Forest := [S f]
abbrev RTree := Tree.r
abbrev RForest := Tree.rList
abbrev T := Tree.tList

def M (f : Forest) : Forest := T (RForest f)

def Miterate (k : Nat) (f : Forest) : Forest := Nat.iterate M k f

theorem m_node (f : Forest) : Tree.m (S f) = S (M f) := rfl

theorem T_involutive (f : Forest) : T (T f) = f := Tree.tList_involutive f

theorem T_injective : Function.Injective T := Function.Involutive.injective T_involutive

theorem RTree_RTree (t : Tree) : RTree (RTree t) = t := Tree.r_involutive t
theorem RForest_RForest (f : Forest) : RForest (RForest f) = f := Tree.rList_involutive f

theorem R_append (xs ys : Forest) :
    RForest (xs ++ ys) = RForest ys ++ RForest xs := Tree.rList_append xs ys

theorem R_cons (t : Tree) (f : Forest) :
    RForest (t :: f) = RForest f ++ [RTree t] := rfl

@[scoped simp] theorem R_singleton (t : Tree) : RForest [t] = [RTree t] := rfl

@[scoped simp] theorem R_wrap (f : Forest) : RForest (wrap f) = wrap (RForest f) := rfl

@[scoped simp] theorem T_nil : T [] = [] := Tree.tList_nil
@[scoped simp] theorem T_cons_node (a b : Forest) : T (S a :: b) = S (T b) :: T a := by
  simp [T, S, Tree.tList]
@[scoped simp] theorem T_wrap (f : Forest) : T (wrap f) = leaf :: T f := by
  simpa only [T_nil] using T_cons_node f []
@[scoped simp] theorem T_cons_leaf (f : Forest) : T (leaf :: f) = wrap (T f) := by
  simpa only [T_nil] using T_cons_node [] f
@[scoped simp] theorem T_wrap_append (f g : Forest) : T (wrap f ++ g) = wrap (T g) ++ T f := T_cons_node f g

@[scoped simp] theorem T_nil_iff (f : Forest) : T f = [] ↔ f = [] :=
  ⟨fun h => T_injective (h.trans T_nil.symm), fun h => h ▸ T_nil⟩

@[scoped simp] theorem R_nil_iff (f : Forest) : RForest f = [] ↔ f = [] :=
  ⟨fun h => (RForest_RForest f).symm.trans ((congrArg RForest h).trans Tree.rList_nil),
    fun h => h ▸ Tree.rList_nil⟩

@[simp] theorem M_nil_iff (f : Forest) : M f = [] ↔ f = [] := by simp [M]

abbrev Minv := Tree.W

@[simp] theorem Minv_M (f : Forest) : Minv (M f) = f := by
  simp [Minv, Tree.W, M, T, RForest]

@[simp] theorem M_Minv (f : Forest) : M (Minv f) = f := by
  simp [Minv, Tree.W, M, T, RForest]

@[simp] theorem R_M_eq_Minv_R (f : Forest) :
    RForest (M f) = Minv (RForest f) := by
  rfl

def bar (f g : Forest) : Forest := T (T g ++ T f)

def L : Nat → Forest
  | 0 => []
  | n + 1 => .cons leaf (L n)

def P : Nat → Forest
  | 0 => []
  | n + 1 => wrap (P n)

@[simp] theorem T_bar (f g : Forest) : T (bar f g) = T g ++ T f := by simp [bar]

theorem bar_assoc (f g h : Forest) : bar (bar f g) h = bar f (bar g h) := by
  apply T_injective; simp [T_bar, List.append_assoc]

@[simp] theorem L_zero : L 0 = [] := rfl
@[simp] theorem L_succ (n : Nat) : L (n + 1) = .cons leaf (L n) := rfl
@[simp] theorem P_zero : P 0 = [] := rfl
@[simp] theorem P_succ (n : Nat) : P (n + 1) = wrap (P n) := rfl

theorem pnat_cast_eq (n : PNat) : n - 1 + 1 = (n : Nat) :=
  Nat.succ_pred_eq_of_pos n.2

theorem L_pos (n : PNat) : L n = List.cons leaf (L (n - 1)) := by
  rw [← pnat_cast_eq n, L_succ]; simp

theorem P_pos (n : PNat) : P n = wrap (P (n - 1)) := by
  rw [← pnat_cast_eq n, P_succ]; simp

@[simp] theorem L_append_leaf : ∀ n : Nat, L n ++ [leaf] = L (n + 1)
  | 0 => rfl
  | n + 1 => by simp [L, L_append_leaf n]

@[simp] theorem T_L : ∀ n : Nat, T (L n) = P n
  | 0 => T_nil
  | n + 1 => by simp [L, P, T_L n]

@[simp] theorem T_P : ∀ n : Nat, T (P n) = L n
  | 0 => T_nil
  | n + 1 => by simp [P, T_P n, L]

@[simp] theorem R_L : ∀ n : Nat, RForest (L n) = L n
  | 0 => rfl
  | n + 1 => by rw [L, R_cons, R_L n, show RTree leaf = leaf from rfl, L_append_leaf]; rfl

@[simp] theorem R_P : ∀ n : Nat, RForest (P n) = P n
  | 0 => rfl
  | n + 1 => by simp [P, R_P n]

end Forests.Families
