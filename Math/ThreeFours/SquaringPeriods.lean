import Math.ThreeFours.AdditiveSieve
import Math.ThreeFours.QuotientSieve

/-! Exact squaring periods for whole residue rings. -/
namespace ThreeFours.QDomain.Depth
set_option autoImplicit false
set_option maxRecDepth 8192
open Nat

/-- Every residue repeats after d more squarings starting at depth j. -/
def Wrap (m j d : ℕ) : Prop := ∀ x : ZMod m, sqIter x (j+d) = sqIter x j

private theorem exponent_gap (j d : ℕ) : 2^(j+d) = 2^j + 2^j * (2^d-1) := by
  rw [pow_add,← mul_one_add, Nat.add_sub_of_le (show 1 ≤ 2^d from Nat.one_le_two_pow)]

theorem wrap_prime_iff {q j d : ℕ} (hq : q.Prime) :
    Wrap q j d ↔ q - 1 ∣ 2^j * (2^d - 1) := by
  let : Fact q.Prime := ⟨hq⟩
  simp only [Wrap,sqIter_eq,exponent_gap j d,pow_add]
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α:=(ZMod q)ˣ)).mp inferInstance
    rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
    rw [← hg,orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact mul_left_cancel₀ (pow_ne_zero _ g.ne_zero)
      ((h g).trans (mul_one _).symm)
  · rintro ⟨k,hk⟩ x
    by_cases zero : x = 0
    · rw [zero,zero_pow (by positivity : (2^j:ℕ) ≠ 0),zero_mul]
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one zero,one_pow,mul_one]

private theorem wrap_nat {m j d : ℕ} (hm : m ≠ 0) :
    Wrap m j d ↔ ∀ x : ℕ, x^(2^(j+d)) ≡ x^(2^j) [MOD m] := by
  simp only [Wrap,sqIter_eq,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow]
  exact ⟨fun h x => h _,fun h x => by
    let : NeZero m := ⟨hm⟩
    simpa using h x.val⟩

private theorem wrap_four {j d : ℕ} (hj : 0 < j) : Wrap 4 j d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  intro x
  have f : ∀ a : ZMod 4, a^2=0 ∨ a^2=1 := by decide
  rw [sqIter_eq,sqIter_eq,Nat.succ_add,pow_succ',pow_succ' 2 i,pow_mul,pow_mul]
  rcases f x with h|h <;> simp [h]

private theorem odd_gap {d : ℕ} (hd : 0 < d) : Odd (2^d-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ]
  have h : 0 < 2^k := by positivity
  exact ⟨2^k-1, by omega⟩

private theorem wrap_part {q j d : ℕ} (hd : 0 < d) (part : q.Prime ∨ q = 4) :
    Wrap q j d ↔ q.totient ∣ 2^j * (2^d-1) := by
  rcases part with p|rfl
  · rw [Nat.totient_prime p,wrap_prime_iff p]
  rw [show Nat.totient 4 = 2 by decide]
  cases j with
  | zero =>
    simp only [pow_zero,one_mul,← even_iff_two_dvd,Nat.not_even_iff_odd.mpr (odd_gap hd),iff_false]
    intro h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    specialize h 2
    rw [sqIter_eq,sqIter_eq,zero_add,pow_succ',pow_mul,
        show (2:ZMod 4)^2 = 0 by decide,zero_pow (by positivity : (2^k:ℕ) ≠ 0),pow_zero,pow_one] at h
    exact (by decide : (0:ZMod 4) ≠ 2) h
  | succ k =>
    exact iff_of_true (wrap_four (by omega))
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)

/-- The lcm of the orders of the component unit groups gives the exact
condition for charts made of distinct primes and an optional factor 4. -/
theorem wrap_parts_iff {ps : List ℕ} {j d : ℕ} (hd : 0 < d)
    (co : ps.Pairwise Coprime) (parts : ∀ q ∈ ps, q.Prime ∨ q = 4) :
    Wrap ps.prod j d ↔ ps.toFinset.lcm Nat.totient ∣ 2^j * (2^d-1) := by
  have pos (q : ℕ) (h : q ∈ ps) : q ≠ 0 := (parts q h).elim Nat.Prime.ne_zero (by omega)
  rw [wrap_nat (List.prod_ne_zero (fun h => pos _ h rfl)),Finset.lcm_dvd_iff]
  simp only [List.mem_toFinset]
  constructor
  · intro h q hq
    apply (wrap_part hd (parts q hq)).mp
    exact (wrap_nat (pos q hq)).mpr (fun x => (h x).of_dvd (List.dvd_prod hq))
  · intro h x
    apply (modEq_list_prod_iff co).mpr
    intro i
    have mem := ps.get_mem i
    exact (wrap_nat (pos _ mem)).mp ((wrap_part hd (parts _ mem)).mpr (h _ mem)) x

/-- Separate the transient length from the period of the squaring cycle. -/
theorem dyadic_period_iff {j d k b : ℕ} (hd : 0 < d) (hb : Odd b) :
    2^k*b ∣ 2^j * (2^d-1) ↔ k ≤ j ∧ orderOf (2 : ZMod b) ∣ d := by
  have h : 0 < 2^d := by positivity
  rw [orderOf_dvd_iff_pow_eq_one,← Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
  have eq : (2:ZMod b)^d = 1 ↔ b ∣ 2^d-1 := by
    rw [← Nat.modEq_iff_dvd' h,← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow,
        Nat.cast_ofNat,eq_comm]
  rw [eq]
  constructor
  · intro hh
    exact ⟨((coprime_two_left.mpr (odd_gap hd)).pow_left k).dvd_of_dvd_mul_right
        ((dvd_mul_right _ _).trans hh),
      ((coprime_two_right.mpr hb).pow_right j).dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hh)⟩
  exact fun e => Nat.mul_dvd_mul e.1 e.2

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
