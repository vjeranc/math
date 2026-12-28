import Mathlib
import Math.Shared.Graded

/-! An exact two-sided test for a global price on a binary expression grammar.
Labels need no operations, order, discrete topology or decidable equality.
Forward facts cost strictly less than r. Backward facts demand strictly more
than r, and consume only forward facts. This file does not enumerate trees. -/
namespace Center
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u

structure Grammar (X : Type u) where
  atom : X → ℕ → Prop
  step : X → X → Prop
  join : X → X → X → Prop

variable {X : Type u} (G : Grammar X)
/-- The shared derivation relation specialized to natural costs. -/
abbrev Build (x : X) (i : ℕ) : Prop :=
  ThreeFours.Graded.Build (fun k y => G.atom y k) G.step G.join i x

structure Legal (p : X → ℕ) : Prop where
  atom : ∀ {x i}, G.atom x i → p x ≤ i
  step : ∀ {x z}, G.step x z → p z ≤ p x
  join : ∀ {x y z}, G.join x y z → p z ≤ p x + p y

variable {G} {p : X → ℕ} {x y z : X} {i j a : ℕ}

theorem Legal.sound (hp : Legal G p) (b : Build G x i) : p x ≤ i := by
  apply b.bound (fun i x => p x ≤ i)
  · exact fun h => hp.atom h
  · exact fun ih h => (hp.step h).trans ih
  exact fun ih jh h => (hp.join h).trans (Nat.add_le_add ih jh)

variable (G) (T : X → Prop) (B r : ℕ)

/-- Every construction of any target must cost at least B. -/
def Safe := ∀ ⦃x i⦄, T x → Build G x i → B ≤ i

/-- Only contexts of cost < B-r enter this inductive definition. -/
inductive Ask : X → ℕ → Prop
  | root {x : X} : T x → Ask x B
  | step {x z : X} {a : ℕ} : G.step x z → Ask z a → Ask x a
  | left {x y z : X} {a j : ℕ} : G.join x y z → Ask z a → Build G y j →
      j < r → r+j < a → Ask x (a-j)
  | right {x y z : X} {a i : ℕ} : G.join x y z → Ask z a → Build G x i →
      i < r → r+i < a → Ask y (a-i)

/-- No expensive states are joined. -/
structure Checks : Prop where
  atom : ∀ {x a i}, Ask G T B r x a → G.atom x i → a ≤ i
  join : ∀ {z a x y i j}, Ask G T B r z a → G.join x y z →
    Build G x i → i < r → Build G y j → j < r → a ≤ i+j

/-- A verified low or high price has a short construction or short context. -/
structure Centered (p : X → ℕ) : Prop where
  legal : Legal G p
  goal : ∀ {x}, T x → B ≤ p x
  cap : ∀ x, p x ≤ B
  low : ∀ {x}, p x < r → Build G x (p x)
  high : ∀ {x}, r < p x → Ask G T B r x (p x)

variable {G T B r}

theorem Ask.range (h : Ask G T B r x a) (rb : r < B) : r < a ∧ a ≤ B := by
  induction h with
  | root => omega
  | step _ _ ih => exact ih
  | left | right => omega

theorem Ask.lower (h : Ask G T B r x a) (hp : Legal G p)
    (goal : ∀ {t}, T t → B ≤ p t) : a ≤ p x := by
  induction h with
  | root hit => exact goal hit
  | step e _ ih => exact ih.trans (hp.step e)
  | left e _ w _ _ ih =>
    have := hp.join e
    have := hp.sound w
    omega
  | right e _ w _ _ ih =>
    have := hp.join e
    have := hp.sound w
    omega

theorem Ask.bound (h : Ask G T B r x a) (s : Safe G T B)
    (w : Build G x i) : a ≤ i := by
  induction h generalizing i with
  | root hit => exact s hit w
  | step e _ ih => exact ih (.unary w e)
  | left e _ v _ _ ih =>
    have := ih (.binary w v e)
    omega
  | right e _ v _ _ ih =>
    have := ih (.binary v w e)
    omega

theorem Safe.checks (h : Safe G T B) : Checks G T B r where
  atom ask l := ask.bound h (.lit l)
  join ask e u _ v _ := ask.bound h (.binary u v e)

/-- Failure at the two frontiers already gives a real cheaper derivation. -/
theorem Checks.meet (c : Checks G T B r) (w : Build G x i) (lo : i < r)
    (h : Ask G T B r x a) : a ≤ i := by
  induction w with
  | lit l => exact c.atom h l
  | unary _ e ih => exact ih lo (.step e h)
  | binary u v e _ _ => exact c.join h e u (by omega) v (by omega)

variable (G T B r)
private theorem first (x : X) : ∃ i, i = r ∨ (i < r ∧ Build G x i) :=
  ⟨r,Or.inl rfl⟩
def inside (x : X) : ℕ := Nat.find (first G r x)
def demand (x : X) : ℕ :=
  Nat.findGreatest (fun a => a = r ∨ Ask G T B r x a) B
/-- Use only the truncated frontiers. Default price is r. -/
def price (x : X) : ℕ :=
  if r < demand G T B r x then demand G T B r x else inside G r x

variable {G T B r}

private theorem first_cases (G : Grammar X) (r : ℕ) (x : X) :
    inside G r x = r ∨ (inside G r x < r ∧ Build G x (inside G r x)) :=
  Nat.find_spec (first G r x)

private theorem ask_cases (G : Grammar X) (T : X → Prop) (x : X) (rb : r < B) :
    demand G T B r x = r ∨ Ask G T B r x (demand G T B r x) :=
  Nat.findGreatest_spec (P := fun a => a = r ∨ Ask G T B r x a) rb.le (Or.inl rfl)

theorem low_spec (h : price G T B r x < r) : Build G x (price G T B r x) := by
  unfold price at *
  split at h <;> rename_i hh
  · omega
  · rw [ite_eq_right hh]
    rcases first_cases G r x with e|e
    · omega
    exact e.2

theorem high_spec (rb : r < B) (h : r < price G T B r x) :
    Ask G T B r x (price G T B r x) := by
  unfold price at *
  split at h <;> rename_i hh
  · rw [ite_eq_left hh]
    exact (ask_cases G T x rb).resolve_left (by omega)
  · rcases first_cases G r x with e|e <;> omega

theorem ask_le_price (rb : r < B) (a' : Ask G T B r x a) : a ≤ price G T B r x := by
  obtain ⟨ha,hb⟩ := a'.range rb
  have v : a ≤ demand G T B r x := Nat.le_findGreatest hb (.inr a')
  unfold price
  rw [ite_eq_left (ha.trans_le v)]
  exact v

theorem price_cap (G : Grammar X) (T : X → Prop) (x : X) (rb : r < B) :
    price G T B r x ≤ B := by
  by_cases h : r < price G T B r x
  · exact ((high_spec rb h).range rb).2
  omega

theorem Checks.light (c : Checks G T B r) (rb : r < B)
    (w : Build G x i) (h : i < r) : price G T B r x ≤ i := by
  by_cases u : r < price G T B r x
  · exact c.meet w h (high_spec rb u)
  have f : inside G r x ≤ i := Nat.find_min' (first G r x) (.inr ⟨h,w⟩)
  unfold price at *
  split <;> split at u <;> omega

/-- The arithmetic hinge. Two default-or-higher prices pay for any output.
With a low operand, transfer the demand across the join using its witness. -/
theorem Checks.centered (c : Checks G T B r) (rb : r < B) (br : B ≤ r+r) :
    Centered G T B r (price G T B r) where
  goal h := ask_le_price rb (.root h)
  cap x := price_cap G T x rb
  low h := low_spec h
  high h := high_spec rb h
  legal := by
    let P := price G T B r
    have hi {x : X} (h : r < P x) : Ask G T B r x (P x) := high_spec rb h
    have lo {x : X} (h : P x < r) : Build G x (P x) := low_spec h
    constructor
    · intro x i w
      change P x ≤ i
      by_cases h : r < P x
      · exact c.atom (hi h) w
      by_cases l : i < r
      · exact c.light rb (.lit w) l
      omega
    · intro x z e
      change P z ≤ P x
      by_cases h : r < P z
      · exact ask_le_price rb (.step e (hi h))
      by_cases l : P x < r
      · exact c.light rb (.unary (lo l) e) l
      omega
    · intro x y z e
      change P z ≤ P x + P y
      have b : P z ≤ B := price_cap G T z rb
      by_contra! h
      by_cases u : r < P z
      · by_cases l : P x < r
        · by_cases v : r + P x < P z
          · have t : P z - P x ≤ P y := ask_le_price rb (.right e (hi u) (lo l) l v)
            omega
          have j : P y < r := by omega
          have := c.join (hi u) e (lo l) l (lo j) j
          omega
        have j : P y < r := by omega
        have t : P z - P y ≤ P x :=
          ask_le_price rb (.left e (hi u) (lo j) j (by omega))
        omega
      have l : P x < r := by omega
      have j : P y < r := by omega
      have t : P z ≤ P x + P y :=
        c.light rb (.binary (lo l) (lo j) e) (by omega)
      omega

theorem test_iff (G : Grammar X) (T : X → Prop) (rb : r < B) (br : B ≤ r+r) :
    Safe G T B ↔ Checks G T B r := by
  refine ⟨fun h => h.checks,fun c x i t w => ?_⟩
  have cp := c.centered rb br
  exact (cp.goal t).trans (cp.legal.sound w)

/-- The same price is closest to the flat price r at every label at once.
This compares against all legal prices attaining the requested bounds. -/
theorem Centered.nearest (c : Centered G T B r p) {q : X → ℕ} (h : Legal G q)
    (g : ∀ {t}, T t → B ≤ q t) (x : X) :
    (p x = r) ∨ (p x < r ∧ q x ≤ p x) ∨ (r < p x ∧ p x ≤ q x) := by
  rcases lt_trichotomy (p x) r with l|e|u
  · exact .inr (.inl ⟨l,h.sound (c.low l)⟩)
  · exact .inl e
  · exact .inr (.inr ⟨u,(c.high u).lower h g⟩)

theorem Centered.unique (c : Centered G T B r p) {q : X → ℕ}
    (d : Centered G T B r q) : p = q := by
  funext x
  have := c.nearest d.legal (fun t => d.goal t) x
  have := d.nearest c.legal (fun t => c.goal t) x
  omega

end
end Center
