import Math.ThreeFours.SquaringOrbits
import Math.ThreeFours.AdditiveSieve
import Math.ThreeFours.QuotientSieve

/-! Exact squaring periods for whole residue rings. -/
namespace ThreeFours.QDomain.Depth
set_option autoImplicit false
set_option maxRecDepth 8192
open Nat

private abbrev OrderTest {m : ℕ} (x : ZMod m) (r : ℕ) :=
  x^r = 1 ∧ ∀ p ∈ r.primeFactorsList, x^(r/p) ≠ 1

private theorem OrderTest.order {m r : ℕ} {x : ZMod m} (pos : 0 < r)
    (test : OrderTest x r) : orderOf x = r :=
  orderOf_eq_of_pow_and_pow_div_prime pos test.1 fun p hp dv =>
    test.2 p ((mem_primeFactorsList pos.ne').mpr ⟨hp,dv⟩)

private theorem order12 {b : ℕ} (h : OrderTest (2 : ZMod b) 12) : orderOf (2:ZMod b) = 12 :=
  h.order (by decide)

/-- The window used in the additive chart has the least possible
start and period for a uniform identity on the whole ring. -/
theorem additive_window_iff {j d : ℕ} (hd : 0 < d) :
    Wrap Sieve.M j d ↔ 2 ≤ j ∧ 12 ∣ d := by
  change Wrap Sieve.ps.prod j d ↔ _
  rw [wrap_parts_iff hd (by decide) (by decide),
      show Sieve.ps.toFinset.lcm Nat.totient = 2^2*315 by decide,
      dyadic_period_iff hd (by decide : Odd 315),order12 (b:=315) (by decide +kernel)]

/-- The quotient chart needs three more transient squarings. -/
theorem quotient_window_iff {j d : ℕ} (hd : 0 < d) :
    Wrap QuotientSieve.M j d ↔ 5 ≤ j ∧ 12 ∣ d := by
  change Wrap QuotientSieve.ps.prod j d ↔ _
  rw [wrap_parts_iff hd (by decide) (by decide),
      show QuotientSieve.ps.toFinset.lcm Nat.totient = 2^5*4095 by decide,
      dyadic_period_iff hd (by decide : Odd 4095),order12 (b:=4095) (by decide +kernel)]

/-- Project a repetition at a specific point to a prime factor. -/
private theorem forces {m q n j d r : ℕ} (dv : q ∣ m) (prime : q.Prime)
    (period : sqIter ((n : ZMod m)-4) (j+d) = sqIter ((n : ZMod m)-4) j)
    (pos : 0 < r) (test : OrderTest ((n:ZMod q)-4) r) :
    r ∣ 2^j * (2^d-1) := by
  let : Fact q.Prime := ⟨prime⟩
  let x := (n:ZMod q)-4
  have nz : x ≠ 0 := by
    intro h
    have e : x^r = 1 := test.1
    rw [h,zero_pow pos.ne'] at e
    exact zero_ne_one e
  rw [sqIter_eq,sqIter_eq,exponent_gap j d,pow_add] at period
  have h := congrArg (ZMod.castHom dv (ZMod q)) period
  simp only [map_mul,map_pow,map_sub,map_natCast,map_ofNat] at h
  have ord : orderOf x = r := test.order pos
  rw [← ord,orderOf_dvd_iff_pow_eq_one]
  exact mul_left_cancel₀ (pow_ne_zero _ nz) (h.trans (mul_one _).symm)

/-- Subtracting the literal 4 from either initial target already attains
the worst-case additive window. -/
theorem additive_shift_iff {n j d : ℕ} (hd : 0 < d) (t : n = 91 ∨ ∃ L, n = Family.N L) :
    sqIter ((n : ZMod Sieve.M)-4) (j+d) = sqIter ((n : ZMod Sieve.M)-4) j ↔
      2 ≤ j ∧ 12 ∣ d := by
  refine ⟨fun h => ?_,fun bounds => (additive_window_iff hd).mpr bounds _⟩
  have a : 60 ∣ 2^j * (2^d-1) := by
    apply forces (q:=61) (by decide) (by decide) h (by decide)
    rcases t with rfl|⟨L,rfl⟩
    · decide +kernel
    rw [← ZMod.natCast_mod, (Family.at_test L (by decide)).1]
    decide +kernel
  have b : 9 ∣ 2^j * (2^d-1) := by
    rcases t with rfl|⟨L,rfl⟩
    · exact dvd_trans (by decide : 9 ∣ 36) (forces (q:=37) (by decide) (by decide) h
        (by decide) (by decide +kernel))
    apply dvd_trans (by decide : 9 ∣ 18)
    apply forces (q:=19) (by decide) (by decide) h (by decide)
    rw [← ZMod.natCast_mod, (Family.at_test L (by decide)).1]
    decide +kernel
  have f : 2^2*45 ∣ 2^j * (2^d-1) := Nat.lcm_dvd a b
  rwa [dyadic_period_iff hd (by decide : Odd 45),order12 (b:=45) (by decide +kernel)] at f

/-- The same translation also attains the full quotient window. -/
theorem quotient_shift_iff {n j d : ℕ} (hd : 0 < d) (t : n = 91 ∨ ∃ L, n = Family.N L) :
    sqIter ((n : ZMod QuotientSieve.M)-4) (j+d) = sqIter ((n : ZMod QuotientSieve.M)-4) j ↔
      5 ≤ j ∧ 12 ∣ d := by
  refine ⟨fun h => ?_,fun bounds => (quotient_window_iff hd).mpr bounds _⟩
  have a : 96 ∣ 2^j * (2^d-1) := by
    apply forces (q:=97) (by decide) (by decide) h (by decide)
    rcases t with rfl|⟨L,rfl⟩
    · decide +kernel
    rw [← ZMod.natCast_mod, (Family.at_test L (by decide)).1]
    decide +kernel
  have b : 65 ∣ 2^j * (2^d-1) := by
    rcases t with rfl|⟨L,rfl⟩
    · exact dvd_trans (by decide : 65 ∣ 130) (forces (q:=131) (by decide) (by decide) h
        (by decide) (by decide +kernel))
    apply forces (q:=131) (by decide) (by decide) h (by decide)
    rw [← ZMod.natCast_mod, (Family.at_test L (by decide)).1]
    decide +kernel
  have f : 2^5*195 ∣ 2^j * (2^d-1) := Nat.lcm_dvd a b
  rwa [dyadic_period_iff hd (by decide : Odd 195),order12 (b:=195) (by decide +kernel)] at f

end ThreeFours.QDomain.Depth

#print axioms ThreeFours.QDomain.Depth.additive_shift_iff
#print axioms ThreeFours.QDomain.Depth.quotient_shift_iff
