import Math.ThreeFours.AdditiveSieve
import Math.ThreeFours.QuotientSieve
import Math.ThreeFours.SingleDigit

/-! Move the signed digit to the target side once. The only possible
two-digit branch left by the two charts and the derangement obstruction
is a quotient with positive 199-adic valuation in its denominator. -/

namespace ThreeFours.QDomain
open SingleDigit (magnitude_digit)
set_option autoImplicit false

theorem high_quotient {T x y : ℚ}
    (simple : ∃ t ∈ Sieve.atlas.ts, Checks.Rep T (t:Sieve.R))
    (quotient : ∃ t ∈ QuotientSieve.ts, Checks.Rep T (t:QuotientSieve.V))
    (der : ∀ {m s : ℕ} {Z B : ℚ}, Atom Z → 0 < B → |B| = |T + Z| →
      B^(2^s:ℕ) = (numDerangements m:ℚ) → False)
    (wx : Atom x) (wy : Shadow y) (ny : y ≠ 0) (eq : |x+y| = T) :
    ∃ (s : ℕ) (Z X Y : ℚ), Atom Z ∧ |y| = |T+Z| ∧ Table.Digit X ∧ Table.Digit Y ∧
      0 < Y ∧ |y|^(2^s:ℕ) = X/Y ∧ 0 < p Y := by
  obtain ⟨s,u,g,e⟩ := wy
  obtain ⟨z,wz,cut⟩ := Depth.move_atom wx eq
  have rest := Sieve.remaining simple wz cut g e
  have out : |(|y|)| = |T+z| := (abs_abs _).trans cut
  rcases rest with ⟨m,d⟩|⟨a,b,wa,wb,nb,d⟩
  · exact (der (m:=m) (s:=s) wz (abs_pos.mpr ny) out d).elim
  have r := QuotientSieve.vanishes quotient wz out (magnitude_digit wa)
    (magnitude_digit wb) (abs_pos.mpr nb) d
  exact ⟨s,z,|a|,|b|,wz,cut,magnitude_digit wa,magnitude_digit wb,abs_pos.mpr nb,d,
    Growth.high (magnitude_digit wb) (abs_pos.mpr nb) r⟩

end ThreeFours.QDomain
