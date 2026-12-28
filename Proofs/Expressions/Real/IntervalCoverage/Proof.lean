import Proofs.Expressions.Real.IntervalCoverage.Statement
import Proofs.Expressions.Real.IntervalCoverage.Data
import Proofs.Expressions.Real.IntervalCoverage.WideData
import Math.FourCountBounds.Examples

/-! Global upper bounds for the original real-valued expression grammar. -/
namespace ThreeFours.Tape
open Data
set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 300000

theorem start4 : Range 4 877 :=
  (tile_good (b:=2048) (by decide) ok_window).range (by decide +kernel) (by decide)

theorem b265 : Writes 1 ((265:ℕ):ℝ) := Batch.v5.nat (by decide +kernel)
theorem b720 : Writes 1 ((720:ℕ):ℝ) := Batch.v8.nat (by decide +kernel)
theorem b133496 : Writes 1 ((133496:ℕ):ℝ) := Batch.v14.nat (by decide +kernel)

theorem start5 : Range 5 1597 := by
  intro n hn
  by_cases h : n ≤ 877
  · exact pad (start4 n h) (by decide)
  have w := (start4 (n-720) (by omega)).add b720
  rw [← Nat.cast_add,Nat.sub_add_cancel (by omega : 720 ≤ n)] at w
  exact w

theorem residue265 : Complete 265 3 1438 :=
  (tile_good (by decide : 0 < 265) ok_small265).complete (by decide +kernel)
theorem residue720 : Complete 720 3 230000000000000000000000 :=
  (tile_good (by decide : 0 < 720) ok_small720).complete (by decide +kernel)

theorem digits : Complete 133496 5 41000000000 := by
  have a := tile_good (by decide : 0 < 133496) src3_ok
  have p := spread_good (by decide) a src2_ok
  have f := (p.weaken (e:=41000000000) (by decide)).join (tile_good (by decide) ok_extra)
  exact f.complete (by decide +kernel)

theorem small_tower (t : ℕ) : Range (4+4*t) (871 * 265^t + 6) :=
  tower (by decide) b265 residue265 (a:=6) (c:=871) start4 (by decide) t

theorem start9 : Range 9 421621 :=
  tower (by decide) b265 residue265 (a:=6) (c:=1591) start5 (by decide) 1

/-- Uniform in the integer and the digit budget. -/
theorem six_step (t : ℕ) : Range (9+6*t) (114493 * 133496^t + 307128) :=
  tower (by decide) b133496 digits (a:=307128) (c:=114493) start9 (by decide) t

theorem for_budget {k n : ℕ} (h : 9 ≤ k)
    (bound : n ≤ 114493 * 133496^((k-9)/6) + 307128) : Writes k (n:ℝ) :=
  pad (six_step _ n bound) (by omega)

#print axioms start4
#print axioms start5
#print axioms residue720
#print axioms digits
#print axioms small_tower
#print axioms six_step
#print axioms for_budget
end ThreeFours.Tape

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
  rcases bound with ⟨l,h⟩|⟨l,h⟩
  · exact pad ((six_step ((k-9)/6)).signed n h) (by omega)
  exact pad ((wide_step ((k-363)/6)).signed n h) (by omega)

#print axioms large_digits
#print axioms wide_step
#print axioms signed
end ThreeFours.Tape.Wide

/-- A base-265 expansion extends the range by four fours per step. -/
alias ThreeFours.Tape.coverage_base_265 := ThreeFours.Tape.small_tower

/-- A base-133496 expansion extends the range by six fours per step. -/
alias ThreeFours.Tape.coverage_base_133496 := ThreeFours.Tape.six_step

/-- The factorial-base expansion starts at a larger initial budget. -/
alias ThreeFours.Tape.coverage_base_362880 := ThreeFours.Tape.Wide.wide_step

namespace Proofs.Expressions.Real.IntervalCoverage
open ThreeFours ThreeFours.Tape

theorem proof : Statement :=
  ⟨fun t => (small_tower t).signed, start5.signed, fun t => (six_step t).signed,
    fun t => (Wide.wide_step t).signed, Examples.upper4, Examples.upper5⟩

#print axioms proof
end Proofs.Expressions.Real.IntervalCoverage
