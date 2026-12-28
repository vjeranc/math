import Math.ThreeFours.ScalingResidues
import Proofs.Expressions.Real.MinimumFor91.Residues

/-! The two dyadic exponents are deliberately independent. After
clearing the inner roots we can combine the powers of 91. -/
namespace ThreeFours.NinetyOne
open QDomain QDomain.Checks QDomain.Depth Residues
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩

def T (k : ℕ) : ℚ := 91^(2^k:ℕ)
theorem Tpos (k : ℕ) : 0 < T k := by unfold T; positivity
theorem Tpow (k s : ℕ) : (T k)^(2^s:ℕ) = T (k+s) := by
  unfold T; rw [pow_add (2:ℕ),pow_mul]

/-- Orient a ratio so that the one-digit factor is in the numerator. -/
def Stretch (Z U : ℚ) : Prop :=
  ∃ k s : ℕ, U = T k * Z^(2^s:ℕ) ∨ Z^(2^s:ℕ) = T k * U

def Rescaled (Z U : ℚ) : Prop :=
  Stretch Z U ∨ ∃ k s : ℕ, T k = U * Z^(2^s:ℕ)

variable {Z U B : ℚ}
theorem rescale {k s : ℕ} (f : Table.Scale (T k) Z B) (e : B^(2^s:ℕ) = U) :
    Rescaled Z U := by
  subst U
  rcases f with f|f|f
  · exact .inr ⟨k+s,s,by rw [← Tpow,f,mul_pow]⟩
  · exact .inl ⟨k+s,s,.inl (by rw [← Tpow,f,mul_pow])⟩
  exact .inl ⟨k+s,s,.inr (by rw [← Tpow,← mul_pow,← f])⟩

theorem Rescaled.orient (e : Rescaled Z U) (n : 0 < U) :
    Stretch Z U ∨ Stretch Z U⁻¹ := by
  rcases e with e|⟨k,s,f⟩
  · exact .inl e
  exact .inr ⟨k,s,.inr (by rw [f,mul_comm U,mul_inv_cancel_right₀ n.ne'])⟩

/-- Each chart checks its own target orbit, inverse list and digit residues.
The exponents of 91 and of the one-digit operand remain independent. -/
theorem Residues.Valid.stretch {c : Chart} {zs ti : List ℕ} (ok : Valid c)
    (low : ∃ z ∈ zs, Rep Z (z : ZMod c.M))
    (inverses : ∀ t ∈ c.ts, ∃ i ∈ ti, (t : ZMod c.M) * i = 1) (e : Stretch Z U) :
    ∃ t ∈ c.ts ++ ti, ∃ z ∈ zs, ∃ s : ℕ, Rep U ((t : ZMod c.M) * (z : ZMod c.M)^(2^s:ℕ)) := by
  obtain ⟨k,s,f⟩ := e
  obtain ⟨t,mt,z,mz,h⟩ := scaled_power_residue low (ok.hit k) (Tpos k).ne' inverses f
  exact ⟨t,mt,z,mz,s,h⟩

namespace Low
def ps : List ℕ := [2,31,43,73,127,131,37,61]
def c : Chart := ⟨ps,eval% edges ps,eval% targets91 ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : Valid c := by decide +kernel
abbrev M := c.M
abbrev V := ZMod M
abbrev mag := c.mag
abbrev ts := c.ts
def zs := eval% c.mag.filter (fun z => z%31 != 0)
def invs (l : List ℕ) : List ℕ := c.inverseResidues l
def ti : List ℕ := eval% invs ts
def zi : List ℕ := eval% invs zs

theorem digit {x : ℚ} (w : Table.Digit x) : ∃ t ∈ mag, Rep x (t:V) :=
  ok.1.nonnegative_digit w

private theorem targetInverses : ∀ t ∈ ts, ∃ i ∈ ti, (t:V)*i = 1 := by decide +kernel
private theorem inverses : ∀ t ∈ zs, Nat.Coprime t M → ∃ i ∈ zi, (t:V)*i = 1 := by decide +kernel
private theorem included : ∀ t ∈ mag, t%31 ≠ 0 → t ∈ zs := by decide +kernel

theorem low (w : Digit Z) (l : p Z ≤ 0) : ∃ z ∈ zs, Rep Z (z:V) :=
  ok.1.low_digit (by decide) included ⟨w.1.le,w.2⟩ w.1 l

theorem stretch (w : Digit Z) (l : p Z ≤ 0) (e : Stretch Z U) :
    ∃ t ∈ ts ++ ti, ∃ z ∈ zs, ∃ s : ℕ, Rep U ((t:V)*(z:V)^(2^s:ℕ)) :=
  ok.stretch (low w l) targetInverses e

theorem rescaled (w : Digit Z) (l : p Z ≤ 0) (e : Rescaled Z U)
    {u : V} (hu : Rep U u) :
    ∃ t ∈ ts ++ ti, ∃ z ∈ zs ++ zi, ∃ s : ℕ,
      u = (t:V)*(z:V)^(2^s:ℕ) ∧ (t ∈ ts ∨ z ∈ zs) := by
  obtain ⟨k,s,f⟩ : ∃ k s : ℕ, Table.Scale (T k) (Z^(2^s:ℕ)) U := by
    rcases e with ⟨k,s,f⟩|⟨k,s,f⟩
    · exact ⟨k,s,.inr f⟩
    · exact ⟨k,s,.inl f⟩
  obtain ⟨t,mt,z,mz,h⟩ := scale_residue (low w l) (ok.hit k) (Tpos k).ne'
    targetInverses inverses (by positivity : (2^s:ℕ) ≠ 0) f hu
  exact ⟨t,mt,z,mz,s,h⟩

end Low
end ThreeFours.NinetyOne
