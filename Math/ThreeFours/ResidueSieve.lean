import Math.ThreeFours.ResidueCharts

/-!
A sieve certifies a finite table of allowed residues and disjoint target
residues. Each application chooses its modulus, tables and tests. The
arguments below explain why they cover arbitrarily large inputs.
-/
set_option autoImplicit false

namespace ThreeFours.QDomain.Checks

variable {M : ℕ} {label : ZMod M → Bool} {x y : ℚ}

/-- The noncommutative entry changes sign on exchanging the inputs.
An even label therefore needs only the triangular part of the table. -/
theorem unordered_pairs {xs : List ℕ} (evenLabel : ∀ a, label (-a) = label a)
    (test : ∀ a ∈ xs, ∀ b ∈ xs, a ≤ b →
      label ((a:ZMod M)+b) = false ∧ label ((a:ZMod M)-b) = false ∧
      label ((a:ZMod M)*b) = false) :
    ∀ a ∈ xs, ∀ b ∈ xs, label ((a:ZMod M)+b) = false ∧
      label ((a:ZMod M)-b) = false ∧ label ((a:ZMod M)*b) = false := by
  intro a ha b hb
  rcases le_total a b with h|h
  · exact test a ha b hb h
  obtain ⟨s,d,p⟩ := test b hb a ha h
  exact ⟨by rw [add_comm,s], by rw [← evenLabel,neg_sub,d], by rw [mul_comm,p]⟩

def pairKeys (M : ℕ) (xs : List ℕ) : List ℕ :=
  xs.flatMap fun a => xs.flatMap fun b => if a ≤ b then [a+b, a+M-b, a*b] else []

/-- A label on a rational value is witnessed by an admissible residue.
No invertibility assumption is needed on unrelated denominators. -/
def Marked (label : ZMod M → Bool) (x : ℚ) (b : Bool) : Prop :=
  ∃ r, Rep x r ∧ label r = b

theorem Marked.conflict (h : Marked label x true) (g : Marked label x false) : False := by
  obtain ⟨_,u,c⟩ := h
  obtain ⟨_,v,d⟩ := g
  rw [u.unique v,d] at c
  contradiction

theorem Marked.of_abs (symm : ∀ a, label (-a) = label a)
    {b : Bool} (h : Marked label x b) (e : |y| = |x|) : Marked label y b := by
  rcases abs_eq_abs.mp e with rfl|rfl
  · exact h
  obtain ⟨a,u,v⟩ := h
  exact ⟨-a,u.neg,by rw [symm,v]⟩

/-- At the first factorial divisible by M, every later factorial has
the same residue. The last row of the table already checks this residue. -/
theorem Marked.factorial {k : ℕ} (d : M ∣ k.factorial)
    (table : ∀ i : Fin (k+1), label (i.val.factorial : ℕ) = false) (m : ℕ) :
    Marked label m.factorial false := by
  refine ⟨_,Rep.nat _,?_⟩
  by_cases hm : m < k+1
  · exact table ⟨m,hm⟩
  have hd := dvd_trans d (Nat.factorial_dvd_factorial (show k ≤ m by omega))
  have eq : (m.factorial : ZMod M) = (k.factorial : ZMod M) := by
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, (ZMod.natCast_eq_zero_iff _ _).mpr d]
  rw [eq]
  exact table ⟨k,by omega⟩

/-- The five possible values of a literal made from two fours. -/
def twoDigitFractions : List (ℕ × ℕ) := [(44,1), (22,5), (11,25), (40,9), (4,9)]

def twoDigitResidues (ps : List ℕ) : List ℕ :=
  twoDigitFractions.map fun p => Depth.frac ps p.1 p.2

/-- CRT proposes each representative. Check its denominator, defining
equation and label in the actual residue ring. -/
theorem Marked.literal (ps : List ℕ)
    (table : ∀ p ∈ twoDigitFractions,
      let a : ZMod M := Depth.frac ps p.1 p.2
      p.2 ≠ 0 ∧ p.2.Coprime M ∧ (p.1 : ZMod M) = a*p.2 ∧ label a = false)
    (h : Literal 2 x) : Marked label x false := by
  have row (m n : ℕ) (mem : (m,n) ∈ twoDigitFractions) : Marked label ((m:ℚ)/n) false := by
    obtain ⟨nz,unit,eq,b⟩ := table _ mem
    exact ⟨_,Rep.fraction m n nz unit eq,b⟩
  rcases lit_two h with rfl|rfl|rfl|rfl|rfl
  · simpa using row 44 1 (by decide)
  · exact row 22 5 (by decide)
  · exact row 11 25 (by decide)
  · exact row 40 9 (by decide)
  · exact row 4 9 (by decide)

/-- Ordinary natural power tables are evaluated before casting into the
residue ring. The verifier can also consume other certified evaluators. -/
theorem cast_power_table {bases reps : List ℕ} {bit : Bool}
    (table : ∀ a ∈ bases, ∀ n ∈ reps, label ((a^n : ℕ) : ZMod M) = bit) :
    ∀ a ∈ bases, ∀ n ∈ reps, label ((a : ZMod M)^n) = bit := by
  simpa only [Nat.cast_pow] using table

/-- A mask for the only possible nonintegral exponent numerators, 2 and 4. -/
def numeratorMask (M : ℕ) (bases : List ℕ) (p : ℕ) : ℕ :=
  (bases.flatMap fun a => [a^2,a^4]).foldl (fun m x => m ||| (1 <<< (Depth.key M x % p))) 0

/-- Test the integer residue and rule out the three possible denominators
of a nonintegral one-four exponent. All tests are invariant under reversal
of sign because the sieve uses the smaller residue of a pair of opposites. -/
def rootFilter (tag : ℕ → Bool) (small : ZMod M → Bool) (x : ZMod M) : Bool :=
  tag (min x.val (-x).val) && !small (x^3) && !small (x^5) && !small (x^9)

theorem rootFilter_neg (tag smallTag : ℕ → Bool) (x : ZMod M) :
    let small := fun a : ZMod M => smallTag (min a.val (-a).val)
    rootFilter tag small (-x) = rootFilter tag small x := by
  intro small
  have f (m : ℕ) (hm : Odd m) : small ((-x)^m) = small (x^m) := by
    rw [hm.neg_pow]; simp only [small,neg_neg,min_comm]
  rw [rootFilter,rootFilter,neg_neg,min_comm (-x).val,
    f 3 (by decide),f 5 (by decide),f 9 (by decide)]

theorem rootFilter_pass {tag : ℕ → Bool} {small : ZMod M → Bool} {x : ZMod M}
    (h : rootFilter tag small x = true) :
    tag (min x.val (-x).val) = true ∧
    small (x^3) = false ∧ small (x^5) = false ∧ small (x^9) = false := by
  simpa only [rootFilter,Bool.and_eq_true,Bool.not_eq_true',and_assoc] using h

/-- Small exponents before the periodic part matter for nonunits. -/
theorem periodic_power {A : Type*} [Monoid A] {a : A} {p start n : ℕ}
    (hs : start ≤ p) (periodic : a^(p+start) = a^start) (hn : start ≤ n) :
    a^n = a^(p+n%p) := by
  have loop (m : ℕ) (hm : start ≤ m) (t : ℕ) : a^(m+p*t) = a^m := by
    induction t with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,
        show m+p*i+p = m+p*i-start+(p+start) by omega, pow_add, periodic,
        ← pow_add,Nat.sub_add_cancel (by omega)]
      exact ih
  have r := loop (p+n%p) (by omega) (n/p)
  rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_comm p n] at r
  exact (by simpa using (loop n hn 1).symm : a^n = a^(n+p)).trans r

/-- Closed residues of one-four exponents for an even period. -/
theorem exponent_residue {p n : ℕ} {rs : List ℕ}
    (hp : 0 < p) (ev : Even p) (dvd : p ∣ (265:ℕ).factorial)
    (initial : ∀ i ∈ Depth.seeds, i%p ∈ rs)
    (bounded : ∀ i ∈ rs, i < p) (step : ∀ i ∈ rs, derMod p i ∈ rs)
    (w : Writes 1 n) : n%p ∈ rs := by
  have cl : ∀ r ∈ rs, ∀ m : ℕ, m ≡ r [MOD p] → ∃ t ∈ rs, numDerangements m ≡ t [MOD p] := by
    intro r hr m hm
    refine ⟨_,step r hr,?_⟩
    change numDerangements m % p = derMod p r % p
    rw [der_period p m hp ev,show m%p = r%p from hm,Nat.mod_eq_of_lt (bounded r hr),
      Nat.mod_eq_of_lt (derMod_lt _ _ hp)]
  obtain ⟨i,hi,e⟩ := natural dvd initial cl w
  rw [show n%p = i%p from e,Nat.mod_eq_of_lt (bounded i hi)]
  exact hi

/-- Reduce an exponent when powers repeat after a given transient. -/
theorem reduce_exponent {a n p start : ℕ} {rs reps : List ℕ}
    (hp : start ≤ p) (period : a^(p+start)%M = a^start%M)
    (initial : ∀ i : Fin start, i.val ∈ reps)
    (shift : ∀ b ∈ rs, p+b ∈ reps) (hn : n%p ∈ rs) :
    ∃ k ∈ reps, (a : ZMod M)^n = (a : ZMod M)^k := by
  by_cases h : n < start
  · exact ⟨n,initial ⟨n,h⟩,rfl⟩
  refine ⟨p+n%p,shift _ hn,periodic_power hp ?_ (by omega)⟩
  rw [← Nat.cast_pow,← Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr period

end ThreeFours.QDomain.Checks

namespace ThreeFours.QDomain.Sieve
open Checks
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/- The joint additive sieve reduces integer exponents modulo this period. -/
def exps : List Nat := [
  0, 1, 2, 3, 4, 6, 9, 24, 216, 265, 504, 505, 576, 720, 721, 1009, 1441, 1489, 1729, 1800,
  1945, 2016, 2304, 2456]

def reps : List Nat := [
  0, 1, 2, 3, 4, 2520, 2521, 2522, 2523, 2524, 2526, 2529, 2544, 2736, 2785, 3024, 3025, 3096,
  3240, 3241, 3529, 3961, 4009, 4249, 4320, 4465, 4536, 4824, 4976]

private theorem closedIndex : ∀ t ∈ exps, derMod 2520 t ∈ exps := by decide +kernel

theorem exp_residue {n : ℕ} (w : Writes 1 n) : n%2520 ∈ exps :=
  exponent_residue (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) closedIndex w

theorem reduce_period {M a n : ℕ} (period : a^(2520+5)%M = a^5%M) (w : Writes 1 n) :
    ∃ k ∈ reps, (a : ZMod M)^n = (a : ZMod M)^k :=
  reduce_exponent (by decide : 5 ≤ 2520) period (by decide) (by decide +kernel) (exp_residue w)

theorem index_shape {v : ℚ} (w : Atom v) :
    (v.den = 1 ∧ Writes 1 v.num.natAbs) ∨
    ((v.den = 3 ∨ v.den = 5 ∨ v.den = 9) ∧ (v.num.natAbs = 2 ∨ v.num.natAbs = 4)) := by
  have g : |v|.den = v.den ∧ |v|.num.natAbs = v.num.natAbs := by
    rcases abs_choice v with h|h <;> simp [h]
  rw [← g.1,← g.2]
  rcases magnitude w with ⟨n,h,e⟩|e|e|e
  · rw [e]; left; simpa
  all_goals rw [e]; right; decide +kernel

end ThreeFours.QDomain.Sieve

namespace ThreeFours.QDomain.Depth.Chart
open Checks
variable {c : Chart} {x y u v : ℚ} {label : ZMod c.M → Bool}

theorem Closed.signed (ok : c.Closed) (w : Atom x) :
    ∃ t ∈ c.mag, Rep x (t:ZMod c.M) ∨ Rep x (- (t:ZMod c.M)) := by
  obtain ⟨t,tm,h⟩ := ok.digit w
  refine ⟨t,tm,?_⟩
  rcases abs_choice x with e|e
  · exact Or.inl (e ▸ h)
  · right; simpa only [e,neg_neg] using h.neg

section
variable (ok : c.Closed) (symm : ∀ a, label (-a) = label a)
    (table : ∀ a ∈ c.mag, ∀ b ∈ c.mag,
      label ((a:ZMod c.M)+b) = false ∧ label ((a:ZMod c.M)-b) = false ∧ label ((a:ZMod c.M)*b) = false)
include ok symm table

theorem Closed.sum (wx : Atom x) (wy : Atom y) : Marked label (x+y) false := by
  obtain ⟨a,ma,ha⟩ := ok.signed wx
  obtain ⟨b,mb,hb⟩ := ok.signed wy
  obtain ⟨p,q,_⟩ := table _ ma _ mb
  rw [sub_eq_add_neg] at q
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> refine ⟨_,ha.add hb,?_⟩
  · exact p
  · exact q
  · rw [show -(a:ZMod c.M)+b = -((a:ZMod c.M)+ -b) by ring,symm,q]
  · rw [← neg_add,symm,p]

theorem Closed.mul (wx : Atom x) (wy : Atom y) : Marked label (x*y) false := by
  obtain ⟨a,ma,ha⟩ := ok.signed wx
  obtain ⟨b,mb,hb⟩ := ok.signed wy
  have p := (table _ ma _ mb).2.2
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    exact ⟨_,ha.mul hb,by simp only [neg_mul,mul_neg,symm,p]⟩
end

variable {inverses reps : List ℕ} {r : ZMod c.M}

/-- A rational power uses an ordinary nonnegative exponent in the
residue ring. For a negative numerator the equality itself forces
invertibility, even when the chart modulus is composite. -/
theorem Closed.reduce_power (ok : c.Closed)
    (units : ∀ a ∈ c.mag, Nat.Coprime a c.M → ∃ d ∈ inverses, (a:ZMod c.M)*d = 1)
    (h : Rep u r) (wx : Atom x) (hx : 0 < x) (eq : u^v.den = x^v.num) :
    ∃ a ∈ c.mag ++ inverses, r^v.den = (a:ZMod c.M)^v.num.natAbs := by
  obtain ⟨a,ma,ha⟩ := ok.digit wx
  rw [abs_of_pos hx] at ha
  have hv := h.pow v.den
  rw [eq] at hv
  cases e : v.num with
  | ofNat n =>
    rw [e,Int.ofNat_eq_natCast,zpow_natCast] at hv
    exact ⟨a,List.mem_append_left _ ma,hv.unique (ha.pow n)⟩
  | negSucc n =>
    rw [e,zpow_negSucc] at hv
    have q := (ha.pow (n+1)).mul hv
    rw [mul_inv_cancel₀ (by positivity)] at q
    have one : (a:ZMod c.M)^(n+1) * r^v.den = 1 := q.unique (by simpa using Rep.nat (M:=c.M) 1)
    have unit : IsUnit ((a:ZMod c.M)^(n+1)) :=
      isUnit_of_mul_isUnit_left (y := r^v.den) (by rw [one]; exact isUnit_one)
    have ua := (isUnit_pow_iff (by omega : n+1 ≠ 0)).mp unit
    obtain ⟨d,md,hd⟩ := units a ma ((ZMod.isUnit_iff_coprime _ _).mp ua)
    refine ⟨d,List.mem_append_right _ md,unit.mul_left_cancel ?_⟩
    change (a:ZMod c.M)^(n+1)*r^v.den = (a:ZMod c.M)^(n+1)*(d:ZMod c.M)^(n+1)
    rw [one,← mul_pow,hd,one_pow]

/-- Exclude a power using the integer table or one of the three possible
root tests. The evaluator may be ordinary exponentiation or a certified
bounded algorithm. The bit used by the integer table may have either polarity. -/
theorem Closed.exclude_power (ok : c.Closed)
    {evaluate : ℕ → ℕ → ZMod c.M} {small : ZMod c.M → Bool} {bit : Bool}
    (units : ∀ a ∈ c.mag, Nat.Coprime a c.M → ∃ d ∈ inverses, (a:ZMod c.M)*d = 1)
    (reduce : ∀ {a n : ℕ}, a ∈ c.mag ++ inverses → Writes 1 n →
      ∃ k ∈ reps, (a:ZMod c.M)^n = evaluate a k)
    (table : ∀ a ∈ c.mag ++ inverses, ∀ k ∈ reps, label (evaluate a k) = bit)
    (fractions : ∀ a ∈ c.mag ++ inverses, small ((a:ZMod c.M)^2) = true ∧ small ((a:ZMod c.M)^4) = true)
    (hr : Rep u r) (miss : label r ≠ bit)
    (roots : small (r^3) = false ∧ small (r^5) = false ∧ small (r^9) = false)
    (wx : Atom x) (wv : Atom v) (hx : 0 < x) (eq : u^v.den = x^v.num) : False := by
  obtain ⟨a,ma,p⟩ := ok.reduce_power units hr wx hx eq
  rcases Sieve.index_shape wv with ⟨d,w⟩|⟨d,b⟩
  · obtain ⟨k,mk,z⟩ := reduce ma w
    rw [d,pow_one,z] at p
    exact miss (p.symm ▸ table _ ma _ mk)
  have no : small (r^v.den) = false := by
    rcases d with d|d|d
    · rw [d]; exact roots.1
    · rw [d]; exact roots.2.1
    rw [d]; exact roots.2.2
  rcases b with b|b
  · rw [p,b,(fractions _ ma).1] at no; contradiction
  rw [p,b,(fractions _ ma).2] at no; contradiction

end ThreeFours.QDomain.Depth.Chart
