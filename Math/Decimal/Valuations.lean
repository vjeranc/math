import Math.Decimal.Seeds

set_option autoImplicit false

namespace ThreeFours.Decimal
open Nat
local notation "D" => numDerangements
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-! A common hidden parameter for two valuations. -/
variable {p a b n m : ℕ}

private def prev (p r i : ℕ) :=
  derMod (2*p) ((r%(2*p) + 2*p - i)%(2*p))

private def regular (p r : ℕ) : Prop :=
  (r%2 = 1 → r%p ≠ 0) ∧ (r%2 = 0 → prev p r 1 % p ≠ 0) ∧
    (r%2 = 1 → (prev p r 2 + prev p r 1) % p ≠ 0)

private instance (p r : ℕ) : Decidable (regular p r) := by unfold regular; infer_instance

private theorem units : ∀ r ∈ states, regular 31 r ∧ regular 71 r := by decide +kernel

private theorem Seed.units_at (w : Seed n) (h : 4 ≤ n) (hp : p=31 ∨ p=71) :
    (n%2 = 1 → ¬p ∣ n) ∧ (n%2 = 0 → ¬p ∣ D (n-1)) ∧
    (n%2 = 1 → ¬p ∣ D (n-2) + D (n-1)) := by
  have g : regular p (n%M) := by
    rcases hp with rfl|rfl
    · exact (units _ (w.res h)).1
    · exact (units _ (w.res h)).2
  have shift (i : ℕ) (hi : i ≤ 2) : prev p (n%M) i = D (n-i) % (2*p) := by
    unfold prev
    rw [mod_mod_of_dvd _ (show 2*p ∣ M by rcases hp with rfl|rfl <;> decide),
      der_period _ _ (by omega) (by exact even_two_mul p)]
    congr 1
    rcases hp with rfl|rfl <;> omega
  unfold regular at g
  rw [shift 1 (by decide),shift 2 (by decide)] at g
  unfold M at g
  rcases hp with rfl|rfl <;> omega

/-- At odd indices keep the valuation of the preceding integer. -/
def carry (p n : ℕ) := (n-n%2).factorization p

private theorem unit_mul (ha : a ≠ 0) (hb : ¬p ∣ b) :
    (a*b).factorization p = a.factorization p := by
  rw [Nat.factorization_mul ha (by intro e; exact hb (by rw [e]; simp)),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hb,add_zero]

theorem Seed.carry_der (w : Seed n) (hp : p=31 ∨ p=71) : carry p (D n) = carry p n := by
  by_cases h : 4 ≤ n
  · obtain ⟨_,u,v⟩ := w.units_at h hp
    unfold carry
    rw [Cancel.derParity]
    rcases mod_two_eq_zero_or_one n with e|e
    · rw [e,Nat.sub_zero,Cancel.der_even e,Nat.add_sub_cancel,Nat.sub_zero]
      exact unit_mul (by omega) (u e)
    · rw [e,Nat.sub_self,Nat.sub_zero]
      have g : D n = (n-1)*(D (n-2) + D (n-1)) := by
        obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
        rw [numDerangements_add_two,show k+2-1=k+1 by omega, Nat.add_sub_cancel]
      rw [g]
      exact unit_mul (by omega) (v e)
  rcases hp with rfl|rfl <;> interval_cases n <;> decide +kernel

def Level (a b : ℕ) := ∃ i : ℕ, Seed i ∧ a = i.factorial.factorization 31 ∧
  b = i.factorial.factorization 71

theorem Level.zero : Level 0 0 := ⟨0,.digit (by decide),by decide +kernel,by decide +kernel⟩

private theorem Seed.carried (w : Seed n) : Level (carry 31 n) (carry 71 n) := by
  induction w with
  | @digit i h =>
    have : carry 31 i = 0 ∧ carry 71 i = 0 := by interval_cases i <;> decide +kernel
    rw [this.1,this.2]; exact Level.zero
  | @fact i hi =>
    by_cases h : 2 ≤ i
    · have e := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by decide) h)
      simpa only [carry,e,Nat.sub_zero] using
        (show Level (i.factorial.factorization 31) (i.factorial.factorization 71) from
          ⟨i,hi,rfl,rfl⟩)
    interval_cases i <;> convert Level.zero using 1 <;> decide +kernel
  | der w ih =>
    rw [w.carry_der (.inl rfl),w.carry_der (.inr rfl)]
    exact ih

theorem Seed.level (w : Seed n) : Level (n.factorization 31) (n.factorization 71) := by
  by_cases h : 4 ≤ n
  · rcases mod_two_eq_zero_or_one n with e|e
    · simpa only [carry,e,Nat.sub_zero] using w.carried
    rw [factorization_eq_zero_of_not_dvd ((w.units_at h (.inl rfl)).1 e),
        factorization_eq_zero_of_not_dvd ((w.units_at h (.inr rfl)).1 e)]
    exact Level.zero
  interval_cases n <;> convert Level.zero using 1 <;> decide +kernel

private theorem Seed.origin (w : Seed n) (h : 120 ≤ n) :
    ∃ i : ℕ, 5 ≤ i ∧ UnaryPair i n := by
  cases w with
  | digit => omega
  | @fact i =>
    refine ⟨i,?_,.inl rfl⟩
    by_contra! l; interval_cases i <;> revert h <;> decide
  | @der i =>
    refine ⟨i,?_,.inr rfl⟩
    by_contra! l; interval_cases i <;> revert h <;> decide

private theorem Seed.gap (x : Seed a) (y : Seed b) (l : a < b) (h : 71 ≤ b) :
    a + 31 ≤ b := by
  have hb : 120 ≤ b := by have := y.size; omega
  by_cases ha : 120 ≤ a
  · obtain ⟨i,hi,u⟩ := x.origin ha
    obtain ⟨j,hj,v⟩ := y.origin hb
    have wi := der_bounds (show 3 ≤ i by omega)
    have wj := der_bounds (show 3 ≤ j by omega)
    have big {i j : ℕ} (p : 5 ≤ i) (q : i < j) : 6*i.factorial ≤ j.factorial := by
      apply le_trans _ (factorial_le (show i+1 ≤ j from q))
      rw [factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    rcases lt_trichotomy i j with g|rfl|g
    · have := big hi g
      rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> omega
    · rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> omega
    · have := big hj g
      rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> omega
  have := x.size
  omega

private theorem lt_fact_val (h : a+31 ≤ b) :
    a.factorial.factorization 31 < b.factorial.factorization 31 := by
  have div : a.factorial*31 ∣ b.factorial :=
    dvd_trans (Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by decide) (by omega : 31 ≤ b-a)))
      (Nat.factorial_mul_factorial_dvd_factorial (by omega))
  have g := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr div 31
  rw [Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
      (by decide : Nat.Prime 31).factorization_self] at g
  omega

theorem Level.unique (x : Level a b) (y : Level a m) : b=m := by
  obtain ⟨i,u,rfl,rfl⟩ := x
  obtain ⟨j,v,e,rfl⟩ := y
  by_cases small : i < 71 ∧ j < 71
  · have z {n : ℕ} (l : n < 71) : n.factorial.factorization 71 = 0 :=
      factorization_eq_zero_of_not_dvd (mt (Nat.Prime.dvd_factorial (by decide)).mp l.not_ge)
    rw [z small.1,z small.2]
  rcases lt_trichotomy i j with l|rfl|l
  · exact (lt_fact_val (u.gap v l (by omega))).ne e |>.elim
  · rfl
  · exact (lt_fact_val (v.gap u l (by omega))).ne e.symm |>.elim

end ThreeFours.Decimal
