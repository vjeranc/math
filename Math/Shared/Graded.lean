import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Basic

/-! Separation of targets from graded expression grammars over arbitrary value types. -/
set_option autoImplicit false

namespace ThreeFours.Graded

/-! A grammar with resources in any additive monoid. The two relations
may be partial and need not be single-valued. -/
variable {G H X : Type*} [AddMonoid G] [AddMonoid H]
  {L : G → X → Prop} {U : X → X → Prop} {B : X → X → X → Prop}

inductive Build (L : G → X → Prop) (U : X → X → Prop) (B : X → X → X → Prop) :
    G → X → Prop where
  | lit {i x} : L i x → Build L U B i x
  | unary {i x y} : Build L U B i x → U x y → Build L U B i y
  | binary {i j x y z} : Build L U B i x → Build L U B j y → B x y z → Build L U B (i+j) z

variable {i : G} {x : X}

/-- A closed family of sets bounds the semantics at every grade. -/
theorem Build.bound (w : Build L U B i x) (P : G → X → Prop)
    (lit : ∀ {i x}, L i x → P i x)
    (un : ∀ {i x y}, P i x → U x y → P i y)
    (bin : ∀ {i j x y z}, P i x → P j y → B x y z → P (i+j) z) : P i x := by
  induction w with
  | lit h => exact lit h
  | unary _ h ih => exact un ih h
  | binary _ _ h ih jh => exact bin ih jh h

/-- Forgetting distinctions between resources preserves expressibility. -/
theorem Build.map (w : Build L U B i x) (f : G →+ H) {K : H → X → Prop}
    (lift : ∀ {i x}, L i x → K (f i) x) : Build K U B (f i) x := by
  apply w.bound (fun i x => Build K U B (f i) x)
  · exact fun a => .lit (lift a)
  · exact fun a b => .unary a b
  intro i j _ _ _ a b h
  rw [map_add]
  exact .binary a b h

/-- A two-resource certificate only has to check unary stability, one
binary image, and the literals. The target set is propagated backwards. -/
theorem Build.avoid_two {L : ℕ → X → Prop} {i : ℕ}
    (w : Build L U B i x) (hi : i ≤ 2) (A T : X → Prop)
    (lit : ∀ {i x}, L i x → 0 < i ∧ (i = 1 → A x) ∧ (i ≤ 2 → ¬T x))
    (pres : ∀ {x y}, U x y → A x → A y)
    (back : ∀ {x y}, U x y → T y → T x)
    (sep : ∀ {x y z}, B x y z → A x → A y → ¬T z) : ¬T x := by
  let P (i : ℕ) (x : X) := 0 < i ∧ (i = 1 → A x) ∧ (i ≤ 2 → ¬T x)
  suffices h : P i x from h.2.2 hi
  apply w.bound P lit
  · intro _ _ _ h u
    exact ⟨h.1,fun e => pres u (h.2.1 e),fun k t => h.2.2 k (back u t)⟩
  intro i j _ _ _ h g b
  have := h.1
  have := g.1
  exact ⟨by omega,by intro; omega,fun _ => sep b (h.2.1 (by omega)) (g.2.1 (by omega))⟩

/-- Exact separation criterion at budget two. In the converse direction
take all reachable singletons for A and everything unreachable for T. -/
theorem separation_iff {L : ℕ → X → Prop} (positive : ∀ {i x}, L i x → 0 < i) (Q : X → Prop) :
    (∀ {i x}, i ≤ 2 → Build L U B i x → ¬Q x) ↔
    ∃ A T : X → Prop, (∀ {x}, Q x → T x) ∧
      (∀ {i x}, L i x → 0 < i ∧ (i = 1 → A x) ∧ (i ≤ 2 → ¬T x)) ∧
      (∀ {x y}, U x y → A x → A y) ∧
      (∀ {x y}, U x y → T y → T x) ∧
      (∀ {x y z}, B x y z → A x → A y → ¬T z) := by
  constructor
  · intro missing
    refine ⟨Build L U B 1, fun x => ∀ {i}, i ≤ 2 → ¬Build L U B i x,
      fun q _ h w => missing h w q, ?_, fun u w => .unary w u, ?_, ?_⟩
    · intro i x l
      exact ⟨positive l,fun e => e ▸ Build.lit l,fun h t => t h (.lit l)⟩
    · exact fun u t _ h w => t h (.unary w u)
    exact fun b a c t => t (i:=1+1) le_rfl (.binary a c b)
  rintro ⟨A,T,q,lit,pres,back,sep⟩ i x h w target
  exact w.avoid_two h A T lit pres back sep (q target)

/-- For a cost limit k, only the forward sets A 1,..., A (k-1) matter.
At the last split, check that the binary image misses T. -/
structure Separator (L : ℕ → X → Prop) (U : X → X → Prop) (B : X → X → X → Prop)
    (k : ℕ) (Q : X → Prop) (A : ℕ → X → Prop) (T : X → Prop) : Prop where
  target : ∀ {x}, Q x → T x
  lit : ∀ {i x}, L i x → i < k → A i x
  unary : ∀ {i x y}, 0 < i → i < k → U x y → A i x → A i y
  binary : ∀ {i j x y z}, 0 < i → 0 < j → i+j < k → B x y z → A i x → A j y → A (i+j) z
  back : ∀ {x y}, U x y → T y → T x
  small : ∀ {i x}, L i x → i ≤ k → ¬T x
  split : ∀ {i j x y z}, 0 < i → 0 < j → i+j ≤ k → B x y z → A i x → A j y → ¬T z

/-- All budgets, arbitrary values and partial operations. Forward sets
may be enlarged and the target may also be enlarged if they stay separated. -/
theorem separation_at {L : ℕ → X → Prop} (positive : ∀ {i x}, L i x → 0 < i)
    (k : ℕ) (Q : X → Prop) :
    (∀ {i x}, i ≤ k → Build L U B i x → ¬Q x) ↔
    ∃ A T, Separator L U B k Q A T := by
  constructor
  · intro missing
    refine ⟨Build L U B, fun x => ∀ {i}, i ≤ k → ¬Build L U B i x, ?_⟩
    exact {
      target := fun q _ h w => missing h w q
      lit := fun l _ => .lit l
      unary := fun _ _ u w => .unary w u
      binary := fun _ _ _ b a c => .binary a c b
      back := fun u t _ h w => t h (.unary w u)
      small := fun l h t => t h (.lit l)
      split := fun _ _ h b a c t => t h (.binary a c b) }
  rintro ⟨A,T,s⟩ i x h w q
  let P (i : ℕ) (x : X) := 0 < i ∧ (i < k → A i x) ∧ (i ≤ k → ¬T x)
  suffices g : P i x from g.2.2 h (s.target q)
  apply w.bound P
  · exact fun l => ⟨positive l,s.lit l,s.small l⟩
  · exact fun a u => ⟨a.1,fun e => s.unary a.1 e u (a.2.1 e),fun e t => a.2.2 e (s.back u t)⟩
  intro i j _ _ _ a c b
  have pi := a.1
  have pj := c.1
  exact ⟨by omega,
    fun e => s.binary pi pj e b (a.2.1 (by omega)) (c.2.1 (by omega)),
    fun e => s.split pi pj e b (a.2.1 (by omega)) (c.2.1 (by omega))⟩

end ThreeFours.Graded
