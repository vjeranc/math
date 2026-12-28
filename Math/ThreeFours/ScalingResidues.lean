import Math.ThreeFours.Residues

/-!
# Residues of products and ratios

A chart supplies residues for the target and the one-digit operand. For a
ratio, the proof uses the inverse of just one of these residues. The finite
tests can therefore leave the other list unchanged.
-/
namespace ThreeFours.QDomain
open Checks
set_option autoImplicit false

namespace Depth.Chart
variable {c : Chart} {x : ℚ}

/-- Candidates for inverses of the units among a list of residues. -/
def inverseResidues (c : Chart) (l : List ℕ) : List ℕ :=
  (l.filter (fun z => z.gcd c.M == 1)).map fun z => frac c.parts 1 z

theorem Closed.nonnegative_digit (hc : c.Closed) (w : Table.Digit x) :
    ∃ t ∈ c.mag, Rep x (t : ZMod c.M) := by
  simpa only [abs_of_nonneg w.1] using hc.digit w.2

/-- A positive one-digit value with nonpositive 199-adic valuation cannot
have a residue divisible by 31. -/
theorem Closed.low_digit (hc : c.Closed) {zs : List ℕ} (d : 31 ∣ c.M)
    (included : ∀ t ∈ c.mag, t % 31 ≠ 0 → t ∈ zs)
    (w : Table.Digit x) (hx : 0 < x) (l : p x ≤ 0) :
    ∃ z ∈ zs, Rep x (z : ZMod c.M) := by
  obtain ⟨z,m,hz⟩ := hc.nonnegative_digit w
  refine ⟨z,included _ m ?_,hz⟩
  intro f
  have g := hz.project d
  rw [(ZMod.natCast_eq_zero_iff z 31).mpr (Nat.dvd_of_mod_eq_zero f)] at g
  exact l.not_gt (Growth.high w hx g)

end Depth.Chart

namespace Checks
variable {M n : ℕ} {a b : ZMod M} {x t z u : ℚ} {ts ti zs zi : List ℕ}

/-- An inverse modulo a possibly composite modulus represents the reciprocal.
Swap the numerator and denominator witnessing the original representation. -/
theorem Rep.inv (h : Rep x a) (hx : x ≠ 0) (e : a * b = 1) : Rep x⁻¹ b := by
  obtain ⟨m,r,nr,hr,f,g⟩ := h
  have ha := isUnit_of_mul_isUnit_left (show IsUnit (a * b) by rw [e]; exact isUnit_one)
  refine ⟨r,m,?_,?_,?_,?_⟩
  · intro hm
    exact mul_ne_zero hx (by exact_mod_cast nr : (r:ℚ) ≠ 0) (by rw [f,hm,Int.cast_zero])
  · rw [g]
    exact ha.mul hr
  · rw [← f,inv_mul_cancel_left₀ hx]
  · rw [g,← mul_assoc,mul_comm b,e,one_mul]

/-- Multiply or divide a power of the digit by a nonzero target. -/
theorem scaled_power_residue
    (hz : ∃ j ∈ zs, Rep z (j : ZMod M)) (ht : ∃ i ∈ ts, Rep t (i : ZMod M))
    (nt : t ≠ 0) (it : ∀ i ∈ ts, ∃ k ∈ ti, (i : ZMod M) * k = 1)
    (e : u = t * z^n ∨ z^n = t * u) :
    ∃ i ∈ ts ++ ti, ∃ j ∈ zs, Rep u ((i : ZMod M) * (j : ZMod M)^n) := by
  obtain ⟨j,mj,rj⟩ := hz
  obtain ⟨i,mi,ri⟩ := ht
  rcases e with e|e
  · exact ⟨i,List.mem_append_left _ mi,j,mj,e.symm ▸ ri.mul (rj.pow n)⟩
  obtain ⟨k,mk,f⟩ := it i mi
  refine ⟨k,List.mem_append_right _ mk,j,mj,?_⟩
  have h := (ri.inv nt f).mul (rj.pow n)
  rwa [e,inv_mul_cancel_left₀ nt] at h

/-- Include the remaining orientation, where the target is divided by a
power of the digit. Here the existence of a residue for the quotient and
invertibility of the target imply that the digit is a unit. -/
theorem scale_residue
    (hz : ∃ j ∈ zs, Rep z (j : ZMod M)) (ht : ∃ i ∈ ts, Rep t (i : ZMod M))
    (nt : t ≠ 0) (it : ∀ i ∈ ts, ∃ k ∈ ti, (i : ZMod M) * k = 1)
    (iz : ∀ j ∈ zs, Nat.Coprime j M → ∃ k ∈ zi, (j : ZMod M) * k = 1)
    (hn : n ≠ 0) (e : Table.Scale t (z^n) u) (hu : Rep u a) :
    ∃ i ∈ ts ++ ti, ∃ j ∈ zs ++ zi,
      a = (i : ZMod M) * (j : ZMod M)^n ∧ (i ∈ ts ∨ j ∈ zs) := by
  rcases e with f|f
  · obtain ⟨i,mi,ri⟩ := ht
    obtain ⟨j,mj,rj⟩ := hz
    obtain ⟨k,_,v⟩ := it i mi
    rw [f] at ri
    have eq := ri.unique (hu.mul (rj.pow n))
    have hi := isUnit_of_mul_isUnit_left (show IsUnit ((i : ZMod M) * k) by rw [v]; exact isUnit_one)
    rw [eq] at hi
    have hj := (isUnit_pow_iff hn).mp (isUnit_of_mul_isUnit_right hi)
    obtain ⟨r,mr,w⟩ := iz j mj ((ZMod.isUnit_iff_coprime _ _).mp hj)
    refine ⟨i,List.mem_append_left _ mi,r,List.mem_append_right _ mr,?_,.inl mi⟩
    rw [eq,mul_assoc,← mul_pow,w,one_pow,mul_one]
  obtain ⟨i,mi,j,mj,h⟩ := scaled_power_residue hz ht nt it f
  exact ⟨i,mi,j,List.mem_append_left _ mj,hu.unique h,.inr mj⟩

end Checks
end ThreeFours.QDomain
