import Mathlib

/-! A cut separates a subtree from a context. The labels can belong to
any type. L x i means there is an inside derivation of x costing i.
R t x j means the rest of the tree costs j when x fills the hole for t.
For one cut we can compress labels by q if no spurious cheap splice exists. -/
namespace TreeCost
noncomputable section
set_option autoImplicit false
variable {X S T : Type*}
variable (L : X → ℕ → Prop) (R : T → X → ℕ → Prop) (B : T → ℕ)
variable (q : X → S)

def Valid : Prop :=
  ∀ (t : T) (x y : X) (i j : ℕ), q x = q y → L x i → R t y j → B t ≤ i+j

def Price (p : S → ℕ) : Prop :=
  (∀ x i, L x i → p (q x) ≤ i) ∧ (∀ t y j, R t y j → B t ≤ p (q y) + j)

/-- An exact criterion for a common compression at one separator.
No finiteness of labels, contexts, targets or derivations is required. -/
theorem valid_iff_price {cap : ℕ} (hcap : ∀ t, B t ≤ cap) :
    Valid L R B q ↔ ∃ p : S → ℕ, (∀ s, p s ≤ cap) ∧ Price L R B q p := by
  classical
  constructor
  · intro h
    let P (s : S) (i : ℕ) := i=cap ∨ ∃ x, q x=s ∧ L x i
    have H (s : S) : ∃ i, P s i := ⟨cap,Or.inl rfl⟩
    let p (s : S) := Nat.find (H s)
    refine ⟨p,fun s => Nat.find_min' (H s) (Or.inl rfl),?_,?_⟩
    · intro x i w
      exact Nat.find_min' (H (q x)) (Or.inr ⟨x,rfl,w⟩)
    · intro t y j w
      have spec : P (q y) (p (q y)) := Nat.find_spec (H (q y))
      rcases spec with e|⟨x,hx,u⟩
      · rw [e]
        exact (hcap t).trans (Nat.le_add_right _ _)
      · exact h t x y _ j hx u w
  · rintro ⟨p,_,a,b⟩ t x y i j eq u w
    have hi := a x i u
    rw [eq] at hi
    exact (b t y j w).trans (Nat.add_le_add_right hi _)

/-- For exact labels the only thing to check is the actual cost inequality. -/
theorem exact_cut {cap : ℕ} (hcap : ∀ t, B t ≤ cap) :
    (∀ t x i j, L x i → R t x j → B t ≤ i+j) ↔
    ∃ p : X → ℕ, (∀ x, p x ≤ cap) ∧ Price L R B id p := by
  rw [← valid_iff_price L R B id hcap]
  constructor
  · rintro h t x y i j e u v
    change x = y at e
    subst y
    exact h t x i j u v
  · intro h t x i j u v
    exact h t x x i j rfl u v

/-- Two local inequalities must both be equalities on every attaining proof. -/
theorem tight {p : S → ℕ} (hp : Price L R B q p)
    {t : T} {x : X} {i j : ℕ} (l : L x i) (r : R t x j) (e : i+j=B t) :
    p (q x) = i ∧ B t = p (q x) + j := by
  have := hp.1 x i l
  have := hp.2 t x j r
  omega

/-- A false splice at even one target forces distinct states. -/
theorem forced_apart (h : Valid L R B q)
    {t : T} {x y : X} {i j : ℕ} (l : L x i) (r : R t y j) (e : i+j<B t) :
    q x ≠ q y := fun eq => (Nat.not_le.mpr e) (h t x y i j eq l r)

/-- Intervals of admissible prices at each edge label, simultaneously
for all goals. The empty family of constraints just leaves [0,cap]. -/
def Allowed (cap : ℕ) (x : X) (a : ℕ) : Prop :=
  a ≤ cap ∧ (∀ i, L x i → a ≤ i) ∧ (∀ t j, R t x j → B t ≤ a+j)

theorem interval {cap a b c : ℕ} {x : X}
    (l : Allowed L R B cap x a) (r : Allowed L R B cap x b)
    (ac : a≤c) (cb : c≤b) : Allowed L R B cap x c := by
  refine ⟨cb.trans r.1,fun i u => cb.trans (r.2.1 i u),?_⟩
  intro t j w
  exact (l.2.2 t j w).trans (Nat.add_le_add_right ac _)

theorem valid_iff_intervals {cap : ℕ} (hcap : ∀ t, B t ≤ cap) :
    Valid L R B q ↔ ∃ p : S → ℕ, ∀ x, Allowed L R B cap x (p (q x)) := by
  constructor
  · intro h
    obtain ⟨p,a,b,c⟩ := (valid_iff_price L R B q hcap).mp h
    exact ⟨p,fun x => ⟨a _,b x,fun t => c t x⟩⟩
  · rintro ⟨p,h⟩ t x y i j eq u v
    have l := (h x).2.1 i u
    rw [eq] at l
    exact ((h y).2.2 t j v).trans (Nat.add_le_add_right l _)

end
end TreeCost
