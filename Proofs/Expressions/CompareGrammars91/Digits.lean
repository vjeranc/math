import Proofs.Expressions.CompareGrammars91.Statement
import Proofs.Expressions.Natural.MinimalAlphabet34578.Proof

namespace Proofs.Expressions.CompareGrammars91
open ThreeFours.Quotient ThreeFours.Quotient.Letters ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false

/-- All small unary outputs fit this list, even with no bound on the input. -/
private def Small (x : ℕ) := x ≤ 9 ∨ x = 24 ∨ x = 44

private theorem factor (n : ℕ) (h : n.factorial ≤ 91) : Small n.factorial := by
  have hn : n < 5 := by
    by_contra! h5
    exact (by decide : ¬ (5:ℕ).factorial ≤ 91) ((Nat.factorial_le h5).trans h)
  interval_cases n <;> unfold Small <;> decide

private theorem derange (n : ℕ) (h : numDerangements n ≤ 91) : Small (numDerangements n) := by
  have hn : n ≤ 5 := by
    by_contra! h5
    exact (by decide : ¬ 5 * numDerangements 5 ≤ 91) ((large_D (by decide) h5).trans h)
  interval_cases n <;> unfold Small <;> decide

private theorem small {k} (e : Tree digits k) (hk : k = 1) (h : run id e ≤ 91) :
    Small (run id e) := by
  cases e with
  | atom _ _ w => exact .inl w.1
  | fact t => exact factor _ h
  | der t => exact derange _ h
  | add s t | mul s t | pow s t => have := positive s; have := positive t; omega

private theorem sum {x y : ℕ} (a : x ≤ 91 → Small x) (b : y ≤ 91 → Small y) :
    x + y ≠ 91 := by
  intro h
  have ha := a (by omega)
  have hb := b (by omega)
  unfold Small at *
  omega

private theorem product {x y : ℕ} (a : x ≤ 91 → Small x) (b : y ≤ 91 → Small y) :
    x * y ≠ 91 := by
  intro h
  have dx : x ∣ 91 := ⟨y,h.symm⟩
  have dy : y ∣ 91 := ⟨x,by rw [mul_comm,h]⟩
  rcases a (Nat.le_of_dvd (by decide) dx) with hx|rfl|rfl <;> try omega
  rcases b (Nat.le_of_dvd (by decide) dy) with hy|rfl|rfl <;> try omega
  have := Nat.mul_le_mul hx hy
  omega

private theorem power {x y : ℕ} (a : x ≤ 91 → Small x) : x^y ≠ 91 := by
  intro h
  by_cases hy : y < 2
  · interval_cases y
    · norm_num at h
    · rw [pow_one] at h
      have := a h.le
      unfold Small at this
      omega
  have d : 7 ∣ x := (by decide : Nat.Prime 7).dvd_of_dvd_pow (h.symm ▸ (by decide : 7 ∣ 91))
  have dd : 7^2 ∣ x^y := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow x (by omega))
  rw [h] at dd
  exact (by decide : ¬ (7:ℕ)^2 ∣ 91) dd

theorem digits91 : IsLeast (costs digits id 91) 3 := by
  refine ⟨⟨.mul a7 (.add a4 (.der a4)),by decide⟩, ?_⟩
  rintro k ⟨e,he⟩
  by_contra! hk
  have no : ¬Small (run id e) := by rw [he]; unfold Small; decide
  cases e with
  | atom _ _ w => exact no (.inl w.1)
  | fact _ => exact no (factor _ he.le)
  | der _ => exact no (derange _ he.le)
  | add s t | mul s t | pow s t =>
    have := positive s
    have := positive t
    have a := small s (by omega)
    have b := small t (by omega)
    first | exact sum a b he | exact product a b he | exact power a he

theorem basis91 : IsLeast (restricted basis 91) 3 :=
  (preserves_iff_minima basis).mp ((classification basis).mpr (Finset.Subset.refl _)) 91 3 digits91

end Proofs.Expressions.CompareGrammars91
