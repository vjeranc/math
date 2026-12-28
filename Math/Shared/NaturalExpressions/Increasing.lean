import Math.Shared.NaturalExpressions.Tree

/-! Exact minimization with arbitrary natural-valued leaves and natural charges.
    Legal normal derivations have a single preprocessing step at a leaf,
    followed by strictly increasing internal nodes. -/
namespace ThreeFours.Quotient.Letters
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {L : ℕ → ℕ → Prop} {x y n k i j : ℕ}

theorem der_step (h : 1 ≤ n) : n * numDerangements n ≤ numDerangements (n+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [numDerangements_add_two]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem der_grows (h : 4 ≤ n) : n < numDerangements n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    have e := der_step (n:=n) (by omega)
    have f := Nat.mul_le_mul_right (numDerangements n) (show 2 ≤ n by omega)
    omega

theorem large_D {s : ℕ} (hs : 4 ≤ s) (hx : s < x) : s * numDerangements s ≤ numDerangements x := by
  induction x, hx using Nat.le_induction with
  | base => exact der_step (by omega)
  | succ n h ih =>
    have f := der_step (n:=n) (by omega)
    have g := Nat.mul_le_mul_right (numDerangements n) (show 1 ≤ n by omega)
    omega

theorem pow_grows (hx : 2 ≤ x) (hy : 2 ≤ y) : x < x^y ∧ y < x^y := by
  refine ⟨?_,Nat.lt_pow_self hx⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
  rw [pow_succ]
  have e := Nat.le_pow (a:=x) (b:=m) (by omega)
  have f := Nat.mul_le_mul_right x (show 2 ≤ x^m by omega)
  omega

/-- Only the following outputs of a leaf can be required before the increasing steps. -/
def Low (x n : ℕ) := x ≤ 3 ∧ (n ≤ 1 ∨ (x=3 ∧ n=2))

inductive Rise (L : ℕ → ℕ → Prop) : ℕ → ℕ → Prop where
  | lit {x k : ℕ} : L x k → Rise L x k
  | low {x n k : ℕ} : L x k → Low x n → Rise L n k
  | fact {x i : ℕ} : 3 ≤ x → Rise L x i → Rise L x.factorial i
  | der {x i : ℕ} : 4 ≤ x → Rise L x i → Rise L (numDerangements x) i
  | add {x y i j : ℕ} : 1 ≤ x → 1 ≤ y → Rise L x i → Rise L y j → Rise L (x+y) (i+j)
  | mul {x y i j : ℕ} : 2 ≤ x → 2 ≤ y → Rise L x i → Rise L y j → Rise L (x*y) (i+j)
  | pow {x y i j : ℕ} : 2 ≤ x → 2 ≤ y → Rise L x i → Rise L y j → Rise L (x^y) (i+j)

theorem low_real (e : Tree L k) (h : Low (run id e) n) :
    ∃ a : Tree L k, run id a = n := by
  generalize he : run id e = x at h
  unfold Low at h
  have hx := h.1
  have one : ∃ a : Tree L k, run id a = 1 := by
    interval_cases x
    · exact ⟨.fact e,by simp [run,he]⟩
    · exact ⟨e,he⟩
    · exact ⟨.der e,by simp only [run,he,id_eq]; decide⟩
    · exact ⟨.der (.der e),by simp only [run,he,id_eq]; decide⟩
  obtain ⟨a,ha⟩ := one
  rcases h.2 with h|⟨rfl,rfl⟩
  · interval_cases n
    · exact ⟨.der a,by simp only [run,ha,id_eq]; decide⟩
    · exact ⟨a,ha⟩
  exact ⟨.der e,by simp only [run,he,id_eq]; decide⟩

theorem sound (h : Rise L n k) : k ∈ costs L id n := by
  induction h with
  | lit h => exact ⟨.atom _ _ h,rfl⟩
  | low h l => exact low_real (.atom _ _ h) l
  | fact _ _ ih => obtain ⟨e,rfl⟩ := ih; exact ⟨.fact e,rfl⟩
  | der _ _ ih => obtain ⟨e,rfl⟩ := ih; exact ⟨.der e,rfl⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨a,rfl⟩ := ih; obtain ⟨b,rfl⟩ := jh; exact ⟨.add a b,rfl⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨a,rfl⟩ := ih; obtain ⟨b,rfl⟩ := jh; exact ⟨.mul a b,rfl⟩
  | pow _ _ _ _ ih jh =>
    obtain ⟨a,rfl⟩ := ih; obtain ⟨b,rfl⟩ := jh; exact ⟨.pow a b,rfl⟩

def Cheap (L : ℕ → ℕ → Prop) (n k : ℕ) := ∃ i ≤ k, Rise L n i

theorem small (h : Rise L x k) (l : Low x n) : Cheap L n k := by
  unfold Low at l
  induction h with
  | lit h => exact ⟨_,le_rfl,.low h l⟩
  | low h g =>
    unfold Low at g
    exact ⟨_,le_rfl,.low h (by unfold Low; omega)⟩
  | fact hx _ _ =>
    have f := Nat.factorial_le hx
    have d : (3:ℕ).factorial = 6 := by decide
    omega
  | der hx _ _ => have := der_grows hx; omega
  | @mul a b _ _ ha hb _ _ _ _ =>
    have f : 2*2 ≤ a*b := Nat.mul_le_mul ha hb
    omega
  | @pow a b _ _ ha hb _ _ _ _ =>
    have f : 2^2 ≤ a^b :=
      (Nat.pow_le_pow_left ha 2).trans (Nat.pow_le_pow_right (by omega) hb)
    omega
  | @add a b i j _ _ u v ih jh =>
    by_cases hn : n ≤ 1
    · obtain ⟨p,hp,w⟩ := ih (by omega)
      exact ⟨p,by omega,w⟩
    have : n=2 := by omega
    subst n
    by_cases ha : a=2
    · subst a; exact ⟨i,by omega,u⟩
    have : b=2 := by omega
    subst b; exact ⟨j,by omega,v⟩

theorem Cheap.weaken (h : Cheap L x i) (g : i ≤ j) : Cheap L x j := by
  obtain ⟨a,p,u⟩ := h
  exact ⟨a,p.trans g,u⟩

theorem cheaper_fact (h : Rise L x i) : Cheap L x.factorial i := by
  by_cases hx : 3 ≤ x
  · exact ⟨_,le_rfl,.fact hx h⟩
  have v : x ≤ 2 := by omega
  interval_cases x
  · exact small h (n:=0+1) (by unfold Low; decide)
  · exact ⟨_,le_rfl,h⟩
  · exact ⟨_,le_rfl,h⟩

theorem cheaper_der (h : Rise L x i) : Cheap L (numDerangements x) i := by
  by_cases hx : 4 ≤ x
  · exact ⟨_,le_rfl,.der hx h⟩
  have v : x ≤ 3 := by omega
  apply small h
  unfold Low; interval_cases x <;> decide

theorem cheaper_add (u : Rise L x i) (v : Rise L y j) : Cheap L (x+y) (i+j) := by
  by_cases hx : x=0
  · rw [hx,zero_add]; exact ⟨j,by omega,v⟩
  by_cases hy : y=0
  · rw [hy,add_zero]; exact ⟨i,by omega,u⟩
  exact ⟨_,le_rfl,.add (by omega) (by omega) u v⟩

theorem cheaper_mul (u : Rise L x i) (v : Rise L y j) : Cheap L (x*y) (i+j) := by
  by_cases hx : x=0
  · subst x; rw [zero_mul]; exact ⟨i,by omega,u⟩
  by_cases hy : y=0
  · subst y; rw [mul_zero]; exact ⟨j,by omega,v⟩
  by_cases hx : x=1
  · rw [hx,one_mul]; exact ⟨j,by omega,v⟩
  by_cases hy : y=1
  · rw [hy,mul_one]; exact ⟨i,by omega,u⟩
  exact ⟨_,le_rfl,.mul (by omega) (by omega) u v⟩

theorem cheaper_pow (u : Rise L x i) (v : Rise L y j) : Cheap L (x^y) (i+j) := by
  by_cases hy : y=0
  · subst y; rw [pow_zero]
    exact (small v (n:=1) (by unfold Low; decide)).weaken (by omega)
  by_cases hy' : y=1
  · rw [hy',pow_one]; exact ⟨i,by omega,u⟩
  by_cases hx : x=0
  · subst x; rw [zero_pow hy]; exact ⟨i,by omega,u⟩
  by_cases hx : x=1
  · subst x; rw [one_pow]; exact ⟨i,by omega,u⟩
  exact ⟨_,le_rfl,.pow (by omega) (by omega) u v⟩

theorem normalize (e : Tree L k) : Cheap L (run id e) k := by
  induction e with
  | atom _ _ h => exact ⟨_,le_rfl,.lit h⟩
  | fact _ ih => obtain ⟨_,p,w⟩ := ih; exact (cheaper_fact w).weaken p
  | der _ ih => obtain ⟨_,p,w⟩ := ih; exact (cheaper_der w).weaken p
  | add _ _ ih jh =>
    obtain ⟨_,p,u⟩ := ih; obtain ⟨_,q,v⟩ := jh
    exact (cheaper_add u v).weaken (Nat.add_le_add p q)
  | mul _ _ ih jh =>
    obtain ⟨_,p,u⟩ := ih; obtain ⟨_,q,v⟩ := jh
    exact (cheaper_mul u v).weaken (Nat.add_le_add p q)
  | pow _ _ ih jh =>
    obtain ⟨_,p,u⟩ := ih; obtain ⟨_,q,v⟩ := jh
    exact (cheaper_pow u v).weaken (Nat.add_le_add p q)

theorem exact_budget (L : ℕ → ℕ → Prop) (n k : ℕ) :
    (∃ i ≤ k, i ∈ costs L id n) ↔ Cheap L n k := by
  constructor
  · rintro ⟨i,h,e,rfl⟩
    exact (normalize e).weaken h
  rintro ⟨i,h,w⟩
  exact ⟨i,h,sound w⟩

theorem exact_price (L : ℕ → ℕ → Prop) (n k : ℕ) :
    IsLeast (costs L id n) k ↔ IsLeast {i | Rise L n i} k := by
  constructor
  · intro h
    obtain ⟨i,p,w⟩ := (exact_budget L n k).mp ⟨_,le_rfl,h.1⟩
    obtain rfl := le_antisymm p (h.2 (sound w))
    exact ⟨w,fun _ q => h.2 (sound q)⟩
  intro h
  refine ⟨sound h.1,?_⟩
  intro i hi
  obtain ⟨j,p,w⟩ := (exact_budget L n i).mp ⟨_,le_rfl,hi⟩
  exact (h.2 w).trans p

end ThreeFours.Quotient.Letters
