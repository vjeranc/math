import Math.Decimal.Seeds
import Math.ThreeFours.Radicals

set_option autoImplicit false

/-! ## Rational and real one-digit magnitudes -/

namespace ThreeFours.Decimal
open Nat
variable {x y : ℝ} {a b k n : ℕ}

def Base (x : ℝ) : Prop :=
  (∃ n : ℕ, Seed n ∧ x = n) ∨ ∃ b d : ℕ, (b=9 ∨ b=10) ∧ d ≤ b ∧ b*x = d

def Atom (x : ℝ) : Prop := ∃ k : ℕ, Base (|x|^(2^k:ℕ))

theorem Base.rat (h : Base x) : ∃ q : ℚ, (q:ℝ) = x := by
  rcases h with ⟨n,_,rfl⟩|⟨b,d,h,_,e⟩
  · exact ⟨n,by simp⟩
  have p : 0 < b := by omega
  exact ⟨d/b, by push_cast; rw [div_eq_iff (by positivity),mul_comm,e]⟩

theorem Base.natural (h : Base n) : Seed n := by
  rcases h with ⟨i,u,e⟩|⟨b,d,h,l,e⟩
  · rwa [show n=i by exact_mod_cast e]
  have z : b*n=d := by exact_mod_cast e
  rcases h with rfl|rfl <;> exact .digit (by omega)

private theorem integral {m : ℕ} (p : 0 ≤ x) (q : ∃ r : ℚ, (r:ℝ)=x) (e : x^2=m) :
    ∃ a : ℕ, x=a := by
  obtain ⟨z,rfl⟩ : ∃ z : ℤ, x=z := by
    by_contra he
    exact irrational_nrt_of_notint_nrt 2 m (by simpa using e) he (by decide) q
  have hz : 0 ≤ z := by exact_mod_cast p
  lift z to ℕ using hz
  exact ⟨z,by simp⟩

theorem Base.root (h : Base (x^2)) (p : 0 ≤ x) (q : ∃ r : ℚ, (r:ℝ)=x) : Base x := by
  rcases h with ⟨n,w,e⟩|⟨b,d,h,l,e⟩
  · obtain ⟨a,rfl⟩ := integral p q e
    have eq : a^2=n := by exact_mod_cast e
    subst n
    exact .inl ⟨a,w.root,rfl⟩
  obtain ⟨r,rfl⟩ := q
  have eq : ((b:ℝ)*r)^2 = ((b*d:ℕ):ℝ) := by
    rw [Nat.cast_mul,← e]; ring
  obtain ⟨a,z⟩ := integral (by positivity : 0 ≤ (b:ℝ)*r) ⟨b*r,by simp⟩ eq
  rw [z] at eq
  have sq : a^2=b*d := by exact_mod_cast eq
  exact .inr ⟨b,a,h,by nlinarith,z⟩

theorem Base.atom (h : Base |x|) : Atom x := ⟨0,by simpa⟩

theorem Atom.neg (h : Atom x) : Atom (-x) := by simpa [Atom] using h
theorem Atom.abs (h : Atom x) : Atom |x| := by simpa [Atom] using h

theorem Atom.sqrt (h : Atom x) (p : 0 ≤ x) : Atom (Real.sqrt x) := by
  obtain ⟨k,g⟩ := h
  rw [abs_of_nonneg p] at g
  exact ⟨k+1,by rwa [abs_of_nonneg (Real.sqrt_nonneg _),pow_succ',pow_mul,Real.sq_sqrt p]⟩

theorem Atom.radical (h : Atom x) : Radical x := by
  obtain ⟨k,g⟩ := h
  exact Radical.of_abs ⟨2^k,by positivity,g.rat⟩

theorem Atom.base (h : Atom x) (q : ∃ r : ℚ, (r:ℝ)=x) : Base |x| := by
  obtain ⟨k,g⟩ := h
  obtain ⟨r,rfl⟩ := q
  induction k with
  | zero => simpa using g
  | succ k ih =>
    rw [pow_succ,pow_mul] at g
    exact ih (g.root (by positivity) ⟨|r|^(2^k:ℕ),by simp⟩)

theorem Atom.natural (h : Atom n) : Seed n :=
  Base.natural (by simpa using h.base ⟨n,by simp⟩)

theorem Atom.square (h : Atom x) (irr : Irrational x) : Atom (x^2) := by
  obtain ⟨k,g⟩ := h
  cases k with
  | zero =>
    simp only [pow_zero,pow_one] at g
    rcases abs_choice x with e|e <;> rw [e] at g
    · exact (irr g.rat).elim
    exact (irr.neg g.rat).elim
  | succ k =>
    rw [pow_succ',pow_mul,← abs_pow] at g
    exact ⟨k,g⟩

end ThreeFours.Decimal
