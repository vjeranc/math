import Math.Forests.Prim

/-!
# Generating symmetric forests

Choose the outside pair freely, reflecting the left tree on the right.
A single central tree must itself have a symmetric child forest.
-/

namespace Forests.Tree

inductive Mirror : List Tree → Prop
  | empty : Mirror []
  | center {cs} : Mirror cs → Mirror [.node cs]
  | pair (x : Tree) {xs} : Mirror xs → Mirror (x :: (xs ++ [r x]))

theorem Mirror.fixed {f : List Tree} (h : Mirror f) : rList f = f := by
  induction h with
  | empty => exact rList_nil
  | center _ ih => simp [ih]
  | pair x _ ih => simp [rList, ih]

theorem mirror_of_fixed (f : List Tree) (h : rList f = f) : Mirror f := by
  induction k : forestSize f using Nat.strong_induction_on generalizing f with
  | h k ih =>
    cases f with
    | nil => exact .empty
    | cons x xs =>
      by_cases hxs : xs = []
      · subst xs
        cases x with
        | node cs =>
          have hc : rList cs = cs := by simpa using h
          apply Mirror.center
          exact ih (forestSize cs) (by simp [nodeCount_unfold] at k; omega) cs hc rfl
      · obtain ⟨ys, y, rfl⟩ : ∃ ys y, xs = ys ++ [y] :=
          ⟨_, _, (List.dropLast_append_getLast hxs).symm⟩
        have he : r y = x ∧ rList ys ++ [r x] = ys ++ [y] := by
          simpa [rList] using h
        have hy : y = r x := by rw [← he.1, r_involutive]
        subst y
        have hm := List.append_cancel_right he.2
        apply Mirror.pair
        apply ih (forestSize ys) _ ys hm rfl
        simp [forestSize_append] at k
        have := nodeCount_pos x
        omega

theorem mirror_iff (f : List Tree) : Mirror f ↔ rList f = f :=
  ⟨Mirror.fixed, mirror_of_fixed f⟩

end Forests.Tree
