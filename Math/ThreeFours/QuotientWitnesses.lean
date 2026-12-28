import Math.ThreeFours.OnePrime
import Math.ThreeFours.QuotientGeometry

/-! Each coordinate matters for the separation by `Avoid`.
The competing point is allowed by the local multiplier conditions.
It need not come from an actual quotient. -/

namespace ThreeFours.QuotientGeometry
open QDomain.Depth
set_option autoImplicit false

private theorem residue {L : ℕ} (h : 0 < L) : (Family.N L : V) = 19574 := by
  change (Family.N L : ZMod parts.prod) = ((19574:ℕ) : ZMod parts.prod)
  rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_list_prod_iff (by decide : parts.Pairwise Nat.Coprime)]
  intro i
  have mem := parts.get_mem i
  have small : ∀ q ∈ parts, q = 2 ∨ (q ∈ Family.tests ∧ Family.residue q = 19574 % q) := by
    decide +kernel
  rcases small _ mem with eq|⟨test,e⟩
  · rw [eq,← ZMod.natCast_eq_natCast_iff,(family h).1]
    decide
  exact (Family.at_test L test).1.trans e

private theorem negative {x : ℕ} (h : x ∈ seeds) : Writes 1 ((-(x:ℤ):ℤ):ℝ) := by
  simpa using (OnePrime.seed h).neg

/-- Deleting any one prime identifies a genuine translated target with
a residue outside `Avoid`. Thus no projection to a proper divisor of M
can separate all the translated targets from this same forbidden set. -/
theorem coordinate_needed {L q : ℕ} (h : 0 < L) (hq : q ∈ parts) :
    ∃ (n k : ℕ) (z : ℤ) (b : V), (n = 91 ∨ n = Family.N L) ∧ Writes 1 z ∧
      let a := (n:V)^(2^k:ℕ) + z
      Avoid a ∧ ¬Avoid b ∧ a.val ≡ b.val [MOD M / q] := by
  simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · refine ⟨91,3,-720,43142,.inl rfl,negative (x:=720) (by decide),?_⟩
    decide +kernel
  · refine ⟨Family.N L,3,-4,7656,.inr rfl,negative (x:=4) (by decide),?_⟩
    rw [residue h]
    decide +kernel
  · refine ⟨91,0,-1,29392,.inl rfl,negative (x:=1) (by decide),?_⟩
    decide +kernel
  · refine ⟨91,0,1,7176,.inl rfl,by simpa using one_digit_one,?_⟩
    decide +kernel
  · refine ⟨91,0,0,2093,.inl rfl,by simpa using (OnePrime.seed (x:=0) (by decide)),?_⟩
    decide +kernel

/-- Every proper divisor of the chart modulus loses the separation,
even if the projected test is allowed to be an arbitrary predicate. -/
theorem no_proper_projection {L d : ℕ} (h : 0 < L) (div : d ∣ M) (small : d < M)
    (test : ℕ → Prop)
    (accept : ∀ (n k : ℕ) (z : ℤ), (n = 91 ∨ n = Family.N L) → Writes 1 z →
      test (((n:V)^(2^k:ℕ) + z).val % d))
    (reject : ∀ b : V, ¬Avoid b → ¬test (b.val % d)) : False := by
  obtain ⟨v,e⟩ := div
  have ne : v ≠ 1 := by intro one; rw [one,mul_one] at e; omega
  obtain ⟨q,prime,dv⟩ := Nat.exists_prime_and_dvd ne
  have mul : q*d ∣ M := by rw [e,mul_comm q]; exact Nat.mul_dvd_mul_left d dv
  have mem : q ∈ parts :=
    mem_list_primes_of_dvd_prod (Nat.prime_iff.mp prime)
      (fun p hp => Nat.prime_iff.mp ((by decide : ∀ p ∈ parts, p.Prime) p hp))
      ((dvd_mul_right q d).trans mul)
  obtain ⟨n,k,z,b,hn,w,_,bad,eq⟩ := coordinate_needed h mem
  have same := eq.of_dvd (Nat.dvd_div_of_mul_dvd mul)
  exact reject b bad ((show _ % d = b.val % d from same) ▸ accept n k z hn w)

#print axioms no_proper_projection
end ThreeFours.QuotientGeometry
