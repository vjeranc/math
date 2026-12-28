import Math.Shared.NaturalExpressions.Operations
namespace ThreeFours.Quotient
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {A : Type*} {m t : ℕ}

/-- Natural powers, including 0^0 = 1. This is a finite test. -/
def Power (t m : ℕ) :=
  ∀ a b x y : ℕ, Tail t m a b → Tail t m x y → Tail t m (a^x) (b^y)

theorem power_iff (hm : 0 < m) :
    Power t m ↔ ∀ a < m, a^t ≡ a^(t+m) [MOD m] := by
  constructor
  · intro p a _
    exact (p a a t (t+m) (.inl rfl) (Tail.step (le_refl t))).cong
  intro f a b x y ab xy
  have left : Tail t m (a^x) (b^x) := by
    by_cases z : x=0
    · exact .inl (by simp [z])
    rcases ab with rfl|⟨u,v,e⟩
    · exact .inl rfl
    exact .inr ⟨u.trans (Nat.le_self_pow z _),v.trans (Nat.le_self_pow z _),e.pow x⟩
  apply left.trans
  have g : Holds t m (fun e => b^e) := by
    apply (one_step _).mpr
    intro n h
    have r : b ≡ b%m [MOD m] := by simp [Nat.ModEq]
    have e := (r.pow t).trans ((f _ (Nat.mod_lt b hm)).trans (r.pow (t+m)).symm)
    have w := e.mul_right (b^(n-t))
    rw [← pow_add,← pow_add,Nat.add_sub_of_le h,
      show t+m+(n-t)=n+m by omega] at w
    by_cases z : t = 0
    · exact .inr ⟨by omega,by omega,w⟩
    by_cases u : b=0
    · exact .inl (by simp [u,zero_pow (show n ≠ 0 by omega),zero_pow (show n+m ≠ 0 by omega)])
    by_cases l : b = 1
    · exact .inl (by simp [l])
    have big (i : ℕ) (p : t ≤ i) : t ≤ b^i :=
      p.trans (Nat.lt_pow_self (by omega : 1 < b)).le
    exact .inr ⟨big n h,big _ (by omega),w⟩
  exact g x y xy

/-- Addition and the three free natural unary operations alone force any
    exact state system on the full natural domain to be trivial or injective.
    It is enough for roots to be compatible on perfect squares. -/
theorem rigidity (q : ℕ → A) (a : Forward q)
    (f : ∀ x y, q x = q y → q x.factorial = q y.factorial)
    (d : ∀ x y, q x = q y → q (numDerangements x) = q (numDerangements y))
    (s : ∀ x y : ℕ, q (x^2) = q (y^2) → q x = q y) :
    Function.Injective q ∨ ∀ x y, q x = q y := by
  by_cases inj : Function.Injective q
  · exact .inl inj
  obtain ⟨t,m,pos,h⟩ := a.classify inj
  have u := (fact_iff (t:=t) pos).mp (fun x y e => (h _ _).mp (f x y ((h _ _).mpr e)))
  have v := ((der_iff (t:=t) pos).mp (fun x y e => (h _ _).mp (d x y ((h _ _).mpr e)))).1
  have w := ((sqrt_iff (t:=t) pos).mp (fun x y e => (h _ _).mp (s x y ((h _ _).mpr e)))).1
  have zero : t=0 := by omega
  subst t
  have one : m = 1 := Nat.dvd_one.mp u
  subst m
  exact .inr (fun x y => (h x y).mpr (.inr ⟨by omega,by omega,by simp [Nat.ModEq,Nat.mod_one]⟩))

end ThreeFours.Quotient
