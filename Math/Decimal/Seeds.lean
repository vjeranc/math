import Math.ThreeFours.Unary

set_option autoImplicit false

/-! ## Arithmetic of the one-digit integer values -/

namespace ThreeFours.Decimal
open Nat
local notation "D" => numDerangements
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- All integer seeds, with the two unbounded integer operations. -/
inductive Seed : ℕ → Prop where
  | digit {n} : n ≤ 9 → Seed n
  | fact {n} : Seed n → Seed n.factorial
  | der {n} : Seed n → Seed (D n)

variable {a b n m : ℕ}

/-- Only twelve inputs can occur below 120. -/
theorem Seed.size (w : Seed n) : n ≤ 9 ∨ n = 24 ∨ n = 44 ∨ 120 ≤ n := by
  cases w with
  | digit h => exact .inl h
  | @fact i =>
    by_cases h : 5 ≤ i
    · exact .inr (.inr (.inr ((show 120 ≤ 5! by decide).trans (factorial_le h))))
    interval_cases i <;> decide
  | @der i =>
    by_cases h : 6 ≤ i
    · have a := (show 720 ≤ 6! by decide).trans (factorial_le h)
      have := der_bounds (show 3 ≤ i by omega)
      omega
    interval_cases i <;> decide

theorem Seed.mod8 (w : Seed n) : n ≤ 9 ∨ n = 44 ∨ n = 1854 ∨ n%8 = 0 ∨ n%8 = 1 := by
  induction w with
  | digit h => exact .inl h
  | @fact i =>
    by_cases h : 4 ≤ i
    · have : 8 ∣ i.factorial :=
        dvd_trans (by decide : 8 ∣ 4!) (factorial_dvd_factorial h)
      omega
    interval_cases i <;> decide
  | @der i _ ih =>
    rcases ih with h|rfl|rfl|h|h
    · interval_cases i <;> decide
    all_goals
      right; right; right
      rw [der_period 8 _ (by decide) (by decide)]
      first | rw [h]; decide | decide

private theorem nonsq {p : ℕ} (hp : 0 < p) (e : Even p)
    (test : ∀ j : Fin p, j.val^2%p ≠ derMod p (n%p)) : ¬ IsSquare (D n) := by
  rintro ⟨m,hm⟩
  apply test ⟨m%p,mod_lt _ hp⟩
  change (m%p)^2%p = _
  rw [← der_period _ _ hp e,hm,← sq]
  exact ((Nat.mod_modEq _ _).pow 2)

theorem Seed.no_square_der (w : Seed n) (h : 5 ≤ n) : ¬ IsSquare (D n) := by
  rcases w.mod8 with l|rfl|rfl|l|l
  · by_cases eq : n = 8
    · exact der_zero_mod_eight (by omega) (by omega)
    interval_cases n <;> first | exact nonsq (by decide : 0 < 182) (by decide) (by decide +kernel) | omega
  · exact nonsq (by decide : 0 < 26) (by decide) (by decide +kernel)
  · exact nonsq (by decide : 0 < 14) (by decide) (by decide +kernel)
  · exact der_zero_mod_eight (by omega) l
  · exact der_one_mod_eight (by omega) l

theorem Seed.root (w : Seed (n^2)) : Seed n := by
  suffices n^2 ≤ 9 from .digit (by nlinarith)
  generalize he : n^2 = a at w ⊢
  have sqr : IsSquare a := ⟨n,by rw [← he,sq]⟩
  cases w with
  | digit h => exact h
  | @fact i =>
    by_cases h : 2 ≤ i
    · exact (factorial_not_square h sqr).elim
    interval_cases i <;> decide
  | @der i hi =>
    by_cases h : 5 ≤ i
    · exact (hi.no_square_der h sqr).elim
    interval_cases i <;> decide

end ThreeFours.Decimal

namespace ThreeFours.Decimal
open Nat
local notation "D" => numDerangements
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-! The joint residue of a seed is a finite state.
Each derangement step can be computed in four small rings. -/
def M : ℕ := 14 * 11 * 31 * 71
def step (r : ℕ) : ℕ :=
  (72633 * derMod 14 (r%14) + 123256 * derMod 22 (r%22) +
    262416 * derMod 62 (r%62) + 219604 * derMod 142 (r%142)) % M

def starts : List ℕ :=
  [0,4,5,6,7,8,9,24,44,5!,6!,7!,8!,9!,24!,44!]

def states : List ℕ := eval% ((starts.flatMap fun a =>
  (List.range 56).map fun i => step^[i] (a%M)).eraseDups)

private theorem closed : ∀ r ∈ states, step r ∈ states := by decide +kernel
private theorem initial : ∀ a ∈ starts, a%M ∈ states := by decide +kernel

theorem step_correct (n : ℕ) : D n % M = step (n%M) := by
  let a := D n
  have eq {p : ℕ} (h : p ∣ M) (hp : 0 < p) (e : Even p) :
      derMod p ((n%M)%p) = a%p := by
    rw [mod_mod_of_dvd _ h,← der_period _ _ hp e]
  unfold step
  rw [eq (by decide : 14 ∣ M) (by decide) (by decide),
      eq (by decide : 22 ∣ M) (by decide) (by decide),
      eq (by decide : 62 ∣ M) (by decide) (by decide),
      eq (by decide : 142 ∣ M) (by decide) (by decide)]
  change a % M = _
  unfold M
  omega

variable {n : ℕ}

theorem Seed.res (w : Seed n) : 4 ≤ n → n % M ∈ states := by
  induction w with
  | @digit n h =>
    intro h4
    interval_cases n <;> exact initial _ (by decide)
  | @fact i hi =>
    intro h
    rcases hi.size with l|rfl|rfl|l
    · interval_cases i <;> first | exact initial _ (by decide) | exact absurd h (by decide)
    · exact initial _ (by decide)
    · exact initial _ (by decide)
    have d := dvd_trans (show M ∣ 71! by decide +kernel)
      (factorial_dvd_factorial (show 71 ≤ i by omega))
    rw [mod_eq_zero_of_dvd d]
    exact initial 0 (by decide)
  | @der i _ ih =>
    intro h
    by_cases h4 : 4 ≤ i
    · rw [step_correct]; exact closed _ (ih h4)
    interval_cases i <;> exact absurd h (by decide)

end ThreeFours.Decimal
