import Mathlib
/-! Correctness of residue grouping and selective refinement, one mask bit at a time.
Nothing here depends on which moduli form a block or on how many rows collide. -/
namespace ThreeFours.Blocks
set_option autoImplicit false

variable {A B C U V I : Type*}
variable (p : C → A → U) (q : C → B → V)
variable (keep : I → C → U → V → Prop)
def same (S : Set C) (a x : A) := ∀ j ∈ S, p j a = p j x
def fiber (S : Set C) (X : Set A) (a : A) := {x | x ∈ X ∧ same p S a x}
def covers (S : Set C) (X P : Set A) := ∀ x ∈ X, ∃ a ∈ P, same p S a x
def live (i : I) (S : Set C) (a : A) (b : B) :=
  ∀ j ∈ S, keep i j (p j a) (q j b)
def survives (i : I) (S : Set C) (X : Set A) (Y : Set B) :=
  ∃ x ∈ X, ∃ y ∈ Y, live p q keep i S x y

theorem refine (i : I) (S T : Set C) {X P : Set A} {Y Q : Set B}
    (left : covers p S X P) (right : covers q S Y Q) :
    survives p q keep i (S ∪ T) X Y ↔
      ∃ a ∈ P, ∃ b ∈ Q, live p q keep i S a b ∧
        survives p q keep i T (fiber p S X a) (fiber q S Y b) := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨a,ha,u⟩ := left x hx
    obtain ⟨b,hb,v⟩ := right y hy
    refine ⟨a,ha,b,hb,?_,x,⟨hx,u⟩,y,⟨hy,v⟩,fun j hj => h j (.inr hj)⟩
    intro j hj
    rw [u j hj,v j hj]
    exact h j (.inl hj)
  rintro ⟨a,_,b,_,h,x,⟨hx,u⟩,y,⟨hy,v⟩,g⟩
  refine ⟨x,hx,y,hy,?_⟩
  intro j hj
  rcases hj with l|r
  · rw [← u j l,← v j l]
    exact h j l
  exact g j r

#print axioms refine
end ThreeFours.Blocks
