import Math.ThreeFours.ResidueCharts

/-! Exact squaring periods for whole residue rings. -/
namespace ThreeFours.QDomain.Depth
set_option autoImplicit false
set_option maxRecDepth 8192
open Nat

/-- Every residue repeats after d more squarings starting at depth j. -/
def Wrap (m j d : ℕ) : Prop := ∀ x : ZMod m, sqIter x (j+d) = sqIter x j

theorem exponent_gap (j d : ℕ) : 2^(j+d) = 2^j + 2^j * (2^d-1) := by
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

section
variable {R : Type*} [Monoid R] {x y : R} {a d : ℕ}

theorem sqIter_add (z : R) (i j : ℕ) :
    sqIter z (i+j) = sqIter (sqIter z i) j := by
  simp only [sqIter_eq,pow_add,pow_mul]

/-- At the entry to the cyclic part of an orbit we can trade all remaining
forward queries for one lookup. A periodic candidate reaches the entry
exactly when the entry reaches the candidate. -/
theorem reaches_iff (hd : 0 < d) (wrap : sqIter x (a+d) = sqIter x a) :
    (∃ i : ℕ, sqIter x i = y) ↔
      (∃ i < a, sqIter x i = y) ∨
      (sqIter y d = y ∧ ∃ j < d, sqIter y j = sqIter x a) := by
  have shift (k : ℕ) : sqIter x (a+k+d) = sqIter x (a+k) := by
    rw [show a+k+d = a+d+k by omega,sqIter_add x (a+d),wrap,← sqIter_add]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h : i < a
    · exact .inl ⟨_,h,rfl⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    refine .inr ⟨by rw [← sqIter_add,shift],?_⟩
    clear h
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < d
      · by_cases z : k = 0
        · exact ⟨0,hd,by simp [z,sqIter]⟩
        exact ⟨d-k,by omega,by rw [← sqIter_add,show a+k+(d-k) = a+d by omega,wrap]⟩
      rw [show a+k = a+(k-d)+d by omega,shift]
      exact ih (k-d) (by omega)
  · rintro (⟨i,_,e⟩|⟨p,j,hj,e⟩)
    · exact ⟨_,e⟩
    exact ⟨a+(d-j),by rw [sqIter_add,← e,← sqIter_add,Nat.add_sub_of_le hj.le,p]⟩

/-- This covers sums, differences, products, quotients and powers uniformly.
The allowed set can be arbitrary. -/
theorem hits_iff (hd : 0 < d) (wrap : sqIter x (a+d) = sqIter x a) (allowed : R → Prop) :
    (∃ i : ℕ, allowed (sqIter x i)) ↔
      (∃ i < a, allowed (sqIter x i)) ∨
      (∃ y, allowed y ∧ sqIter y d = y ∧ ∃ j < d, sqIter y j = sqIter x a) := by
  constructor
  · rintro ⟨i,h⟩
    rcases (reaches_iff hd wrap).mp ⟨i,rfl⟩ with ⟨k,hk,e⟩|cyc
    · exact .inl ⟨k,hk,e.symm ▸ h⟩
    exact .inr ⟨_,h,cyc⟩
  · rintro (⟨i,_,h⟩|⟨z,h,t⟩)
    · exact ⟨i,h⟩
    obtain ⟨i,rfl⟩ := (reaches_iff hd wrap).mpr (Or.inr t)
    exact ⟨i,h⟩

end

section
variable {M : ℕ} (label : ZMod M → Bool)

/-- For sign-invariant labels the periodicity test allows either sign.
Only candidates on this locus require a scan around the cycle. -/
def backward (x : ZMod M) : Bool :=
  label x || (decide (sqIter x 12 = x ∨ sqIter x 12 = -x) &&
    decide (∃ i : Fin 12, label (sqIter x i.val) = true))

theorem backward_neg (symm : ∀ x, label (-x) = label x) (x : ZMod M) :
    backward label (-x) = backward label x := by
  have eq (i : ℕ) : sqIter (-x) (i+1) = sqIter x (i+1) := by
    rw [sqIter_eq,sqIter_eq,Even.neg_pow (Nat.even_pow.mpr ⟨by decide, Nat.succ_ne_zero i⟩)]
  have step (i : ℕ) : label (sqIter (-x) i) = label (sqIter x i) := by
    cases i with
    | zero => exact symm x
    | succ i => rw [eq]
  simp only [backward, symm, eq 11, neg_neg, step, or_comm]

theorem backward_witness {x : ZMod M} (h : backward label x = true) :
    ∃ i : Fin 12, label (sqIter x i.val) = true := by
  simp only [backward,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.elim (fun t => ⟨0,t⟩) And.right

theorem backward_all {a : ℕ} {x : ZMod M} (wrap : sqIter x (a+12) = sqIter x a)
    (prefixOK : ∀ i : Fin (a+1), label (sqIter x i.val) = true) (s : ℕ) :
    backward label (sqIter x s) = true := by
  simp only [backward,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases (reaches_iff (by decide : 0 < 12) wrap).mp ⟨s,rfl⟩ with ⟨i,hi,e⟩|⟨p,j,hj,e⟩
  · exact .inl (e ▸ prefixOK ⟨i,by omega⟩)
  · exact .inr ⟨.inl p,⟨⟨j,hj⟩,by simp only [e]; exact prefixOK ⟨a,by omega⟩⟩⟩

/-- Keys to propose to the separator. A separate kernel proof checks
the result on both sides, including the periodicity condition. -/
def backwardKeys (m n : ℕ) : List ℕ :=
  let x := (n : ZMod m)
  if sqIter x 12 = x ∨ sqIter x 12 = -x then
    (List.range 12).map fun i => key m (sqIter x i).val
  else [key m n]

def prefixKeys (c : Chart) (a : ℕ) : List ℕ :=
  c.ts.flatMap fun t => c.mag.flatMap fun z =>
    [t+z,t+c.M-z].flatMap fun b => (List.range (a+1)).map fun i =>
      key c.M (sqIter (b:ZMod c.M) i).val

end
end ThreeFours.QDomain.Depth
