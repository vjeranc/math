import Math.Shared.UnaryBounds
import Proofs.Expressions.CompareGrammars91.Statement
import Proofs.Expressions.Natural.MinimalAlphabet34578.Proof

namespace Proofs.Expressions.CompareGrammars91
open ThreeFours.Quotient ThreeFours.Quotient.Letters ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false

open ThreeFours.UnaryBounds (SmallOutput small_factorial small_derangement)

private theorem small {k} (e : Tree digits k) (hk : k = 1) (h : run id e ≤ 91) :
    SmallOutput (run id e) := by
  cases e with
  | atom _ _ w => exact .inl w.1
  | fact t => exact small_factorial (h.trans_lt (by decide : 91 < 120))
  | der t => exact small_derangement (h.trans_lt (by decide : 91 < 120))
  | add s t | mul s t | pow s t => have := positive s; have := positive t; omega

private theorem sum {x y : ℕ} (a : x ≤ 91 → SmallOutput x) (b : y ≤ 91 → SmallOutput y) :
    x + y ≠ 91 := by
  intro h
  have ha := a (by omega)
  have hb := b (by omega)
  unfold SmallOutput at *
  omega

private theorem product {x y : ℕ} (a : x ≤ 91 → SmallOutput x) (b : y ≤ 91 → SmallOutput y) :
    x * y ≠ 91 := by
  intro h
  have dx : x ∣ 91 := ⟨y,h.symm⟩
  have dy : y ∣ 91 := ⟨x,by rw [mul_comm,h]⟩
  rcases a (Nat.le_of_dvd (by decide) dx) with hx|rfl|rfl <;> try omega
  rcases b (Nat.le_of_dvd (by decide) dy) with hy|rfl|rfl <;> try omega
  have := Nat.mul_le_mul hx hy
  omega

private theorem power {x y : ℕ} (a : x ≤ 91 → SmallOutput x) : x^y ≠ 91 := by
  intro h
  by_cases hy : y < 2
  · interval_cases y
    · norm_num at h
    · rw [pow_one] at h
      have := a h.le
      unfold SmallOutput at this
      omega
  have d : 7 ∣ x := (by decide : Nat.Prime 7).dvd_of_dvd_pow (h.symm ▸ (by decide : 7 ∣ 91))
  have dd : 7^2 ∣ x^y := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow x (by omega))
  rw [h] at dd
  exact (by decide : ¬ (7:ℕ)^2 ∣ 91) dd

theorem digits91 : IsLeast (costs digits id 91) 3 := by
  refine ⟨⟨.mul a7 (.add a4 (.der a4)),by decide⟩, ?_⟩
  rintro k ⟨e,he⟩
  by_contra! hk
  have no : ¬SmallOutput (run id e) := by rw [he]; unfold SmallOutput; decide
  cases e with
  | atom _ _ w => exact no (.inl w.1)
  | fact _ => exact no (small_factorial (he.le.trans_lt (by decide : 91 < 120)))
  | der _ => exact no (small_derangement (he.le.trans_lt (by decide : 91 < 120)))
  | add s t | mul s t | pow s t =>
    have := positive s
    have := positive t
    have a := small s (by omega)
    have b := small t (by omega)
    first | exact sum a b he | exact product a b he | exact power a he

theorem basis91 : IsLeast (restricted basis 91) 3 :=
  (preserves_iff_minima basis).mp ((classification basis).mpr (Finset.Subset.refl _)) 91 3 digits91

end Proofs.Expressions.CompareGrammars91
