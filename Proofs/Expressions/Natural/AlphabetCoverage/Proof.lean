import Proofs.Expressions.Natural.AlphabetCoverage.Statement
import Math.Shared.NaturalExpressions.Alphabet

namespace ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {k n : ℕ} {S : Finset ℕ}

/-- A value below four requires at least one leaf below four, even with arbitrarily many unary steps. -/
theorem small_input (e : Tree digits k) (h : run id e < 4) :
    ∃ x ∈ used e, x ≤ 3 := by
  induction e with
  | atom x j _ => exact ⟨x,by simp [used],by change x < 4 at h; omega⟩
  | fact a ih =>
    apply ih
    by_contra! h'
    have g := Nat.factorial_le h'
    change (run id a).factorial < 4 at h
    have : 4 ≤ (4:ℕ).factorial := by decide
    omega
  | der a ih =>
    apply ih
    by_contra! h'
    have g := der_grows h'
    change numDerangements (run id a) < 4 at h
    omega
  | add a b ih _ =>
    simp only [run,id_eq] at h
    obtain ⟨x,g,l⟩ := ih (by omega)
    exact ⟨x,Finset.mem_union.mpr (.inl g),l⟩
  | mul a b ih jh =>
    simp only [run,id_eq] at h
    by_cases v : run id b < 4
    · obtain ⟨x,g,l⟩ := jh v
      exact ⟨x,Finset.mem_union.mpr (.inr g),l⟩
    have z := Nat.mul_le_mul_left (run id a) (show 1 ≤ run id b by omega)
    obtain ⟨x,g,l⟩ := ih (by omega)
    exact ⟨x,Finset.mem_union.mpr (.inl g),l⟩
  | pow a b ih jh =>
    simp only [run,id_eq] at h
    by_cases v : run id b < 4
    · obtain ⟨x,g,l⟩ := jh v
      exact ⟨x,Finset.mem_union.mpr (.inr g),l⟩
    have z := Nat.le_pow (a:=run id a) (b:=run id b) (by omega)
    obtain ⟨x,g,l⟩ := ih (by omega)
    exact ⟨x,Finset.mem_union.mpr (.inl g),l⟩

/-- A decimal alphabet generates every natural number exactly when it contains 0, 1, 2 or 3. -/
theorem coverage (S : Finset ℕ) : covers S ↔ ∃ x ∈ S, x ≤ 3 := by
  constructor
  · intro h
    obtain ⟨k,e,v,u⟩ := h 1
    obtain ⟨x,g,l⟩ := small_input e (by omega)
    exact ⟨x,u g,l⟩
  rintro ⟨x,hx,lx⟩ n
  let a : Tree digits 1 := .atom x 1 ⟨by omega,rfl⟩
  have one : available S 1 1 := by
    have ha : used a ⊆ S := Finset.singleton_subset_iff.mpr hx
    obtain ⟨y,g,ly⟩ : ∃ y : ℕ, run id a = y ∧ y ≤ 3 := ⟨x,rfl,lx⟩
    interval_cases y
    · exact ⟨.fact a,by simp [run,g],ha⟩
    · exact ⟨a,g,ha⟩
    · exact ⟨.der a,by simp only [run,id_eq,g]; decide,ha⟩
    · exact ⟨.der (.der a),by simp only [run,id_eq,g]; decide,ha⟩
  obtain ⟨b,w,u⟩ := one
  induction n with
  | zero => exact ⟨1,.der b,by simp only [run,id_eq,w]; decide,u⟩
  | succ n ih =>
    obtain ⟨j,t,v,f⟩ := ih
    exact ⟨j+1,.add t b,by simp only [run,id_eq,v,w],Finset.union_subset f u⟩

end ThreeFours.Quotient.Letters.Variety

namespace Proofs.Expressions.Natural.AlphabetCoverage

open ThreeFours.Quotient.Letters.Variety

/-- For the natural rules, the single target 1 tests coverage of all natural numbers. -/
theorem covers_iff_reaches_one (S : Finset ℕ) :
    covers S ↔ ∃ k, available S 1 k := by
  refine ⟨fun h => h 1, ?_⟩
  rintro ⟨_, e, he, hu⟩
  obtain ⟨x, hx, lt⟩ := small_input e (by omega)
  exact (coverage S).mpr ⟨x, hu hx, lt⟩

/-- Classify all decimal alphabets that generate every natural target. -/
theorem proof : Statement := coverage

end Proofs.Expressions.Natural.AlphabetCoverage
