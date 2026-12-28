import Math.Shared.NaturalExpressions.Truncate
/-! An optimum for a specified model. A state depends on the natural value.
    Equality to the chosen target must be recoverable from that state. -/
namespace ThreeFours.Quotient
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {A : Type*} {n t m : ℕ} {q : ℕ → A}
def Sees (q : ℕ → A) (n : ℕ) := ∀ x, q x = q n → x = n
def cut (n : ℕ) := max 4 (n+1)
def truncateTo (n x : ℕ) : Fin (cut n + 1) :=
  ⟨cap (cut n) x, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem cutoff (h : ∀ x y, q x = q y ↔ Tail t m x y)
    (pm : 0 < m) (det : Sees q n) : n < t := by
  by_contra! l
  have := det (n+m) ((h _ _).mpr (Tail.step l).symm)
  omega

/-- This lower bound needs only addition, derangement and a target test. -/
theorem sharp_lower [Fintype A] (a : Forward q) (det : Sees q n)
    (d : ∀ x y, q x = q y → q (numDerangements x) = q (numDerangements y)) :
    cut n + 1 ≤ Fintype.card A := by
  obtain ⟨x,y,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite q
  obtain ⟨t,m,pos,h⟩ := a.classify (fun g => ne (g e))
  have p := cutoff h pos det
  have v := ((der_iff (t:=t) pos).mp (fun x y e => (h _ _).mp (d x y ((h _ _).mpr e)))).1
  let f (z : Fin (cut n + 1)) := q z.val
  have inj : Function.Injective f := by
    intro i j eq
    have r := (h i.val j.val).mp eq
    have u := i.isLt
    have w := j.isLt
    unfold cut at u w
    apply Fin.ext
    unfold Tail at r
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem trunc_eq (n x y : ℕ) :
    truncateTo n x = truncateTo n y ↔ Tail (cut n) 1 x y := by
  rw [Fin.ext_iff]
  change min (cut n) x = min (cut n) y ↔ _
  have g : x ≡ y [MOD 1] := by simp [Nat.ModEq,Nat.mod_one]
  unfold Tail
  simp only [g, and_true]
  omega

theorem sharp_upper (n : ℕ) :
    Sees (truncateTo n) n ∧ Forward (truncateTo n) ∧
    (∀ x y, truncateTo n x = truncateTo n y →
      truncateTo n (numDerangements x) = truncateTo n (numDerangements y)) ∧
    (∀ (L : ℕ → ℕ → Prop) (j : ℕ), IsLeast (costs L id n) j ↔
      IsLeast (costs L (cap (cut n)) n) j) := by
  have big : 4 ≤ cut n := le_max_left _ _
  have lt : n < cut n := Nat.lt_of_succ_le (le_max_right _ _)
  refine ⟨?_,?_,?_,fun L j => exact_minimum L big lt⟩
  · intro x e
    have r := (trunc_eq n _ _).mp e
    unfold Tail at r
    omega
  · intro x y z e
    exact (trunc_eq n _ _).mpr (((trunc_eq n _ _).mp e).add z)
  intro x y e
  exact (trunc_eq n _ _).mpr (((der_iff (by decide : 0<1)).mpr
    ⟨.inr big,.inl rfl⟩) _ _ ((trunc_eq n _ _).mp e))

/-- For targets at least two, even addition and exact square root suffice
    to force complete separation, without factorial or division. -/
theorem root_jump (a : Forward q) (det : Sees q n) (hn : 2 ≤ n)
    (s : ∀ x y : ℕ, q (x^2) = q (y^2) → q x = q y) : Function.Injective q := by
  by_contra ne
  obtain ⟨t,m,pos,h⟩ := a.classify ne
  have u := cutoff h pos det
  have w := ((sqrt_iff (t:=t) pos).mp (fun x y e => (h _ _).mp (s x y ((h _ _).mpr e)))).1
  omega

end ThreeFours.Quotient
