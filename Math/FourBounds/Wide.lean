import Math.FourBounds.Universal
import Math.FourBounds.WideData
/-! An asymptotically cheaper base. Its larger offsets need a larger seed. -/
namespace ThreeFours.Tape.Wide
set_option autoImplicit false
set_option maxHeartbeats 260000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 800000

theorem factorial_base : Writes 1 ((362880:ℕ):ℝ) := Batch.v11.nat (by decide +kernel)

theorem large_digits : Complete 362880 5 (height+height) := by
  have old : Bank 3 height Data.src3 :=
    Data.src3_ok.1.bank _ (by decide +kernel)
  have a := tile_good (by decide : 0 < 362880) (old.join bank3)
  have p := spread_good (by decide) a bank2
  have f := p.join ((tile_good (by decide) bank5).weaken (Nat.le_add_right _ _))
  exact f.complete (by decide +kernel)

theorem wide_step (t : ℕ) : Range (363+6*t) (2^1021 * 362880^t + 2^1007) := by
  have base : Range 363 (2^1021 + 2^1007) := by
    intro n h
    exact six_step 59 n (h.trans (by decide +kernel))
  exact tower (by decide) factorial_base large_digits base (by decide +kernel) t

/-- Either certificate may be used for a signed target, with exact budget k. -/
theorem signed {k : ℕ} (n : ℤ)
    (bound : (9 ≤ k ∧ n.natAbs ≤ 114493 * 133496^((k-9)/6) + 307128) ∨
      (363 ≤ k ∧ n.natAbs ≤ 2^1021 * 362880^((k-363)/6) + 2^1007)) :
    Writes k (n:ℝ) := by
  have w : Writes k (n.natAbs:ℝ) := by
    rcases bound with ⟨l,h⟩|⟨l,h⟩
    · exact for_budget l h
    exact pad (wide_step _ _ h) (by omega)
  rw [show (n.natAbs:ℝ) = |(n:ℝ)| by simp] at w
  rcases abs_choice (n:ℝ) with h|h
  · rwa [h] at w
  rw [h] at w
  simpa using w.neg

#print axioms large_digits
#print axioms wide_step
#print axioms signed
end ThreeFours.Tape.Wide
