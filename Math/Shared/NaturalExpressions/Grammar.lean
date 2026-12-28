import Math.Shared.Derangements
/-! Classify reusable summaries on the natural numbers. The value 0 is
    included. Subtraction is required only when both results are legal. -/
namespace ThreeFours.Quotient
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {A : Type*} {q : ℕ → A} {r m : ℕ}

structure Arithmetic (q : ℕ → A) : Prop where
  add : ∀ {a b c d}, q a = q b → q c = q d → q (a+c) = q (b+d)
  sub : ∀ {a b c d}, c ≤ a → d ≤ b → q a = q b → q c = q d → q (a-c) = q (b-d)

theorem Arithmetic.shift (h : Arithmetic q) (a b t : ℕ) :
    q (t+a) = q (t+b) ↔ q a = q b := by
  refine ⟨fun e => ?_,fun e => h.add rfl e⟩
  simpa using h.sub (Nat.le_add_right t a) (Nat.le_add_right t b) e (rfl : q t = q t)

def Modulus (q : ℕ → A) (m : ℕ) := ∀ a b, q a = q b ↔ a ≡ b [MOD m]
theorem arithmetic (h : Modulus q m) : Arithmetic q where
  add x y := (h _ _).mpr (((h _ _).mp x).add ((h _ _).mp y))
  sub l u x y := (h _ _).mpr (Nat.ModEq.sub l u ((h _ _).mp x) ((h _ _).mp y))

theorem multiply (h : Modulus q m) {a b c d : ℕ} (x : q a = q b) (y : q c = q d) :
    q (a*c) = q (b*d) := (h _ _).mpr (((h _ _).mp x).mul ((h _ _).mp y))

/-- The non-injective case of the classification. -/
theorem Arithmetic.classify (h : Arithmetic q) (ne : ¬Function.Injective q) :
    ∃ m : ℕ, 0 < m ∧ Modulus q m := by
  classical
  have some : ∃ t : ℕ, 0 < t ∧ q 0 = q t := by
    have pair : ∃ a b, a < b ∧ q a = q b := by
      unfold Function.Injective at ne
      push Not at ne
      obtain ⟨a,b,e,f⟩ := ne
      rcases lt_or_gt_of_ne f with ab|ba
      · exact ⟨a,b,ab,e⟩
      exact ⟨b,a,ba,e.symm⟩
    obtain ⟨a,b,ab,e⟩ := pair
    exact ⟨b-a,by omega,(h.shift _ _ a).mp (by simpa [Nat.add_sub_of_le ab.le])⟩
  let m := Nat.find some
  obtain ⟨pos,eq⟩ := Nat.find_spec some
  change 0 < m at pos
  change q 0 = q m at eq
  have mult (t : ℕ) : q 0 = q (m*t) := by
    induction t with
    | zero => simp
    | succ t ih => simpa [Nat.mul_succ] using h.add ih eq
  have kernel (n : ℕ) : q 0 = q n ↔ m ∣ n := by
    refine ⟨fun en => ?_,fun ⟨k,e⟩ => e.symm ▸ mult k⟩
    have t : q (n%m) = q n := by
      simpa only [Nat.add_zero,Nat.mod_add_div] using h.add (rfl : q (n%m) = _) (mult (n/m))
    refine Nat.dvd_iff_mod_eq_zero.mpr ?_
    by_contra bad
    exact (Nat.not_le_of_lt (Nat.mod_lt n pos))
      (Nat.find_min' some ⟨Nat.pos_of_ne_zero bad,en.trans t.symm⟩)
  have f (a b : ℕ) (ab : a ≤ b) : q a = q b ↔ a ≡ b [MOD m] := by
    rw [Nat.modEq_iff_dvd' ab,← kernel,← h.shift 0 (b-a) a,Nat.add_zero,Nat.add_sub_of_le ab]
  refine ⟨m,pos,fun a b => ?_⟩
  rcases le_total a b with l|l
  · exact f a b l
  exact ⟨fun e => ((f b a l).mp e.symm).symm,fun e => ((f b a l).mpr e.symm).symm⟩

/-- Input congruence modulo r determines the output congruence modulo m. -/
def Transfers (r m : ℕ) (f : ℕ → ℕ) :=
  ∀ a b, a ≡ b [MOD r] → f a ≡ f b [MOD m]

theorem factorial (hr : 0 < r) (hm : 1 < m) : ¬Transfers r m Nat.factorial := by
  intro f
  have e := f (r*m) 0 (dvd_mul_right r m).modEq_zero_nat
  have g : m ≤ r*m := by nlinarith
  exact (by omega : m ≠ 1) (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp
    (e.symm.trans (Nat.dvd_factorial (by omega : 0 < m) g).modEq_zero_nat)))

/-- No finite input modulus suffices to do exact division by *variable*
    positive denominators, even when both divisions are exact. -/
theorem division (hr : 0 < r) (hm : 1 < m) :
    ¬∀ d a b : ℕ, 0 < d → d*a ≡ d*b [MOD r] → a ≡ b [MOD m] := by
  intro f
  have e := f r 1 0 hr (by simp [Nat.ModEq])
  exact (by omega : m ≠ 1) (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp e))

theorem fixed_divisor (hr : 0 < r) (d : ℕ) :
    (∀ a b : ℕ, d*a ≡ d*b [MOD r] → a ≡ b [MOD m]) ↔
      m ∣ r / Nat.gcd r d := by
  refine ⟨fun f => ?_,fun h a b e => (e.cancel_left_div_gcd hr).of_dvd h⟩
  apply Nat.modEq_zero_iff_dvd.mp
  apply f
  rw [Nat.mul_zero,Nat.modEq_zero_iff_dvd]
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_right r d
  refine ⟨t,?_⟩
  calc d * (r / r.gcd d) = r.gcd d * t * (r / r.gcd d) := by rw [← ht]
       _ = (r / r.gcd d * r.gcd d) * t := by ring
       _ = r*t := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

/-- Root is a partial operation, applied only to actual squares. -/
theorem root (hr : 0 < r) (hm : 1 < m) :
    (∀ a b : ℕ, a^2 ≡ b^2 [MOD r] → a ≡ b [MOD m]) ↔ m = 2 ∧ Even r := by
  constructor
  · intro f
    have dv : m ∣ r := Nat.modEq_zero_iff_dvd.mp (f r 0 ((Nat.modulus_modEq_zero).pow 2))
    have s : (2*r-1)^2 ≡ 1^2 [MOD r] := by
      have e : (2*r-1)^2 = r*(4*(r-1))+1 := by
        have g : 2*r-1+1=2*r := by omega
        have h : r-1+1=r := by omega
        nlinarith
      rw [e,one_pow]
      exact Nat.ModEq.modulus_mul_add
    have g := (f _ _ s).add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*r)] at g
    have h : m ∣ 2 := Nat.modEq_zero_iff_dvd.mp (g.symm.trans (dvd_mul_of_dvd_right dv 2).modEq_zero_nat)
    have em : m = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    subst m
    exact ⟨rfl,even_iff_two_dvd.mpr dv⟩
  rintro ⟨rfl,he⟩ a b e
  have z := e.of_dvd (even_iff_two_dvd.mp he)
  have idem (x : ℕ) : x^2 ≡ x [MOD 2] := by
    rw [Nat.ModEq,Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h]
  exact (idem a).symm.trans (z.trans (idem b))


/-- The order-two recurrence forces m to divide every period.
    Then the alternating sign forces the period to be even. -/
theorem derangement (hr : 0 < r) (hm : 1 < m) :
    Transfers r m numDerangements ↔ m ∣ r ∧ Even r := by
  constructor
  · intro f
    have e (n : ℕ) := f (r+n) n (by simp [Nat.ModEq])
    have e0 : numDerangements r ≡ 1 [MOD m] := e 0
    have e1 : numDerangements (r+1) ≡ 0 [MOD m] := e 1
    have e2 : numDerangements (r+2) ≡ 1 [MOD m] := e 2
    rw [numDerangements_add_two] at e2
    have u := (e0.add e1).mul_left (r+1)
    rw [Nat.add_zero,Nat.mul_one] at u
    have dv : m ∣ r := Nat.modEq_zero_iff_dvd.mp
      (Nat.ModEq.add_right_cancel' 1 (u.symm.trans e2))
    refine ⟨dv,?_⟩
    by_contra v
    have odd := Nat.not_even_iff_odd.mp v
    have h := congrArg (Int.cast : ℤ → ZMod m) (numDerangements_succ r)
    push_cast at h
    have u0 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e0
    have u1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e1
    rw [u0,u1,odd.neg_one_pow,(ZMod.natCast_eq_zero_iff _ _).mpr dv] at h
    have two : (↑(2:ℕ) : ZMod m) = 0 := by
      norm_num at h ⊢
      linear_combination -h
    have dl := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 m).mp two)
    exact v (even_iff_two_dvd.mpr (by rwa [← (show m = 2 by omega)]))
  rintro ⟨dv,even⟩ a b e
  apply Nat.ModEq.of_dvd dv
  change a%r=b%r at e
  rw [Nat.ModEq,der_period r a hr even,der_period r b hr even,e]

/-- A single extra operation with no nontrivial self-compatible modulus
    eliminates *every* non-injective, nonconstant arithmetic quotient. -/
theorem Arithmetic.rigidity (h : Arithmetic q) (f : ℕ → ℕ)
    (keep : ∀ a b, q a = q b → q (f a) = q (f b))
    (bad : ∀ m : ℕ, 1 < m → ¬Transfers m m f) :
    Function.Injective q ∨ ∀ a b, q a = q b := by
  by_cases inj : Function.Injective q
  · exact .inl inj
  obtain ⟨m,pos,g⟩ := h.classify inj
  by_cases t : 1 < m
  · exact False.elim (bad m t (fun a b e => (g _ _).mp (keep a b ((g _ _).mpr e))))
  have : m = 1 := by omega
  subst m
  exact .inr (fun a b => (g a b).mpr (by simp [Nat.ModEq,Nat.mod_one]))

theorem factorial_rigidity (h : Arithmetic q)
    (keep : ∀ a b, q a = q b → q a.factorial = q b.factorial) :
    Function.Injective q ∨ ∀ a b, q a = q b :=
  h.rigidity Nat.factorial keep (fun m u => factorial (by omega) u)

end ThreeFours.Quotient
