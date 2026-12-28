import Math.Shared.NaturalExpressions.Tail
/-! Necessary and sufficient conditions on a threshold t and period m. -/
namespace ThreeFours.Quotient
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {m t : ℕ}

theorem sub_iff (hm : 0 < m) :
    (∀ a b c : ℕ, c ≤ a → c ≤ b → Tail t m a b → Tail t m (a-c) (b-c)) ↔ t = 0 := by
  constructor
  · intro h
    have e := h _ _ t (le_refl t) (Nat.le_add_right t m) (Tail.step (le_refl t))
    unfold Tail at e
    omega
  rintro rfl a b c ca cb e
  exact .inr ⟨by omega,by omega,Nat.ModEq.sub ca cb e.cong (.refl _)⟩

theorem der_le {n : ℕ} (h : 4 ≤ n) : n ≤ numDerangements n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have f := (der_bounds (n:=a+1) (by omega)).1
  rw [Nat.factorial_succ] at f
  have g : 3 ≤ a.factorial := (show 3 ≤ Nat.factorial 3 by decide).trans (Nat.factorial_le (by omega))
  nlinarith

theorem der_iff (hm : 0 < m) :
    Holds t m numDerangements ↔ (t = 0 ∨ 4 ≤ t) ∧ (m = 1 ∨ Even m) := by
  constructor
  · intro h
    constructor
    · by_contra v
      have low : numDerangements t < t := by
        have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
        rcases this with rfl|rfl|rfl <;> decide
      have large := der_le (n:=m*4+t) (by omega)
      have e := h (m*4+t) t (.inr ⟨by omega,le_refl t,Nat.ModEq.modulus_mul_add⟩)
      unfold Tail at e
      omega
    by_cases one : m = 1
    · exact .inl one
    have transfer : Transfers m m numDerangements := by
      intro a b e
      let z := 2*m*t
      have p : t ≤ z := by unfold z; nlinarith
      have d (x : ℕ) : numDerangements (z+x) ≡ numDerangements x [MOD m] := by
        have f := (derangement (r:=2*m) (m:=m) (by omega) (by omega)).mpr
          ⟨dvd_mul_left _ _,⟨m,by omega⟩⟩
        exact f _ _ Nat.ModEq.modulus_mul_add
      have l := (h (z+a) (z+b) (.inr ⟨by omega,by omega,e.add_left z⟩)).cong
      exact (d a).symm.trans (l.trans (d b))
    exact .inr (((derangement hm (by omega)).mp transfer).2)
  rintro ⟨g,f⟩ a b (rfl|⟨x,y,e⟩)
  · exact .inl rfl
  have big (a : ℕ) (u : t ≤ a) : t ≤ numDerangements a := by
    rcases g with rfl|v
    · omega
    exact u.trans (der_le (by omega))
  refine .inr ⟨big a x,big b y,?_⟩
  rcases f with rfl|even
  · simp [Nat.ModEq,Nat.mod_one]
  rw [Nat.ModEq,der_period m a hm even,der_period m b hm even]
  exact congrArg (derMod m) e

/-- On exact roots of squares a threshold can retain only 0 and 1 separately. -/
theorem sqrt_iff (hm : 0 < m) :
    (∀ a b : ℕ, Tail t m (a^2) (b^2) → Tail t m a b) ↔ t ≤ 2 ∧ m ∣ 2 := by
  constructor
  · intro h
    constructor
    · by_contra bad
      let a := t-1
      have s : 2 ≤ a ∧ t=a+1 := by unfold a; omega
      have e := h a (a+m) (.inr ⟨by nlinarith,by nlinarith,(Tail.step (t:=a) (le_refl a)).cong.pow 2⟩)
      unfold Tail at e
      omega
    have all (x y : ℕ) (e : x^2 ≡ y^2 [MOD m]) : x ≡ y [MOD m] := by
      have l (a : ℕ) : t ≤ (m*t+a)^2 := by
        have b : t ≤ m*t+a := by nlinarith
        exact b.trans (Nat.le_self_pow (by decide) _)
      have u (a : ℕ) : m*t+a ≡ a [MOD m] := Nat.ModEq.modulus_mul_add
      exact (u x).symm.trans ((h _ _ (.inr ⟨l x,l y,((u x).pow 2).trans
        (e.trans ((u y).pow 2).symm)⟩)).cong.trans (u y))
    by_cases g : m = 1
    · simp [g]
    exact (by rw [((root hm (by omega)).mp all).1])
  rintro ⟨l,d⟩ a b (f|⟨x,y,e⟩)
  · exact .inl (by nlinarith)
  have sm (n : ℕ) (u : t ≤ n^2) : t ≤ n := by
    by_contra bad
    obtain rfl|rfl : n=0 ∨ n=1 := by omega
    · norm_num at u; omega
    · norm_num at u; omega
  refine .inr ⟨sm a x,sm b y,?_⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp d with rfl|rfl
  · simp [Nat.ModEq,Nat.mod_one]
  exact (root (by decide) (by decide : 1 < 2)).mpr ⟨rfl,by decide⟩ a b e

/-- Equality of denominator states and numerator states forces equality of
    quotient states on all legal exact divisions. -/
def DividesExactly (t m : ℕ) :=
  ∀ c d a b : ℕ, 0 < c → 0 < d → Tail t m c d → Tail t m (c*a) (d*b) → Tail t m a b

theorem div_iff (hm : 0 < m) : DividesExactly t m ↔ t ≤ 1 ∧ m = 1 := by
  constructor
  · intro f
    let d := m*(t+1)
    have h : t < d := by unfold d; nlinarith
    have e : d ≡ 0 [MOD m] := (dvd_mul_right m (t+1)).modEq_zero_nat
    have w := f d d 1 2 (by omega) (by omega) (.inl rfl)
      (.inr ⟨by omega,by omega,by
        rw [mul_one]
        exact e.trans (by simpa using (e.mul_right 2).symm)⟩)
    have z := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp w.cong
    exact ⟨by unfold Tail at w; omega,Nat.dvd_one.mp z⟩
  rintro ⟨l,rfl⟩ c d a b u v _ e
  by_cases z : t = 0
  · exact .inr ⟨by omega,by omega,by simp [Nat.ModEq,Nat.mod_one]⟩
  have zero : a = 0 ↔ b = 0 := by
    have p : c*a = 0 ↔ d*b = 0 := by unfold Tail at e; omega
    simpa [u.ne',v.ne'] using p
  by_cases h : a = 0
  · exact .inl (by rw [h,zero.mp h])
  have := mt zero.mpr h
  exact .inr ⟨by omega,by omega,by simp [Nat.ModEq,Nat.mod_one]⟩

end ThreeFours.Quotient
