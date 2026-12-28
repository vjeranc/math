import Math.Digits.Basis
import Math.Shared.NaturalExpressions.Alphabet

/-! A fixed alphabet sufficient for every minimum.  No search on targets. -/
namespace ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {k n : ℕ} {S : Finset ℕ}

def available (S : Finset ℕ) (n k : ℕ) :=
  ∃ e : Tree digits k, run id e = n ∧ used e ⊆ S

def preserves (S : Finset ℕ) :=
  ∀ n k, IsLeast (costs digits id n) k → available S n k

def covers (S : Finset ℕ) := ∀ n, ∃ k, available S n k

theorem positive (e : Tree digits k) : 0 < k := by
  induction e with
  | atom _ _ h => exact h.2.symm ▸ Nat.zero_lt_one
  | der _ h | fact _ h => exact h
  | add _ _ h _ | mul _ _ h _ | pow _ _ h _ => omega

theorem low_basis (h : n ∈ basis) : n ≤ 8 := by
  simp [basis] at h
  omega

theorem no_fact (x : ℕ) : x.factorial ∉ basis := by
  by_cases h : x < 4
  · interval_cases x <;> decide
  intro u
  have g : 24 ≤ x.factorial :=
    (show 24 ≤ (4:ℕ).factorial by decide).trans (Nat.factorial_le (by omega))
  have := low_basis u
  omega

theorem no_der (x : ℕ) : numDerangements x ∉ basis := by
  by_cases h : x ≤ 4
  · interval_cases x <;> decide
  intro u
  have g : 9 ≤ numDerangements x :=
    (show 9 ≤ 4 * numDerangements 4 by decide).trans (large_D (by decide) (by omega))
  have := low_basis u
  omega

/-- Each of the five targets must itself occur if attained at cost one. -/
theorem forced (e : Tree digits k) (hk : k=1) (h : run id e ∈ basis) :
    run id e ∈ used e := by
  cases e with
  | atom _ _ _ => simp [run,used]
  | fact t => exact absurd h (no_fact (run id t))
  | der t => exact absurd h (no_der (run id t))
  | add a b | mul a b | pow a b =>
    have u := positive a
    have v := positive b
    omega

theorem classification (S : Finset ℕ) : preserves S ↔ basis ⊆ S := by
  constructor
  · intro h n hn
    have opt : IsLeast (costs digits id n) 1 := by
      refine ⟨⟨.atom n 1 ⟨(low_basis hn).trans (by decide),rfl⟩,rfl⟩,?_⟩
      rintro i ⟨e,_⟩
      exact positive e
    obtain ⟨e,rfl,w⟩ := h _ _ opt
    exact w (forced e rfl hn)
  intro w n k h
  obtain ⟨a,rfl⟩ := h.1
  obtain ⟨e,u,f⟩ := reduce a
  exact ⟨e,u,f.trans w⟩

theorem unique_smallest (S : Finset ℕ) :
    preserves S ∧ S.card ≤ 5 ↔ S = basis := by
  rw [classification]
  constructor
  · rintro ⟨h,g⟩
    exact (Finset.eq_of_subset_of_card_le h (g.trans (by decide))).symm
  rintro rfl
  exact ⟨Finset.Subset.refl _,by decide⟩

theorem small_input (e : Tree digits k) (h : run id e < 4) :
    ∃ x ∈ used e, x ≤ 3 := by
  induction e with
  | atom x j _ => exact ⟨x,by simp [used],by change x < 4 at h; omega⟩
  | fact a ih =>
    apply ih
    by_contra! h'
    have g := Nat.factorial_le h'
    change (run id a).factorial < 4 at h
    have : 4 ≤ (4:ℕ).factorial := by decide
    omega
  | der a ih =>
    apply ih
    by_contra! h'
    have g := der_grows h'
    change numDerangements (run id a) < 4 at h
    omega
  | add a b ih _ =>
    simp only [run,id_eq] at h
    obtain ⟨x,g,l⟩ := ih (by omega)
    exact ⟨x,Finset.mem_union.mpr (.inl g),l⟩
  | mul a b ih jh =>
    simp only [run,id_eq] at h
    by_cases v : run id b < 4
    · obtain ⟨x,g,l⟩ := jh v
      exact ⟨x,Finset.mem_union.mpr (.inr g),l⟩
    have z := Nat.mul_le_mul_left (run id a) (show 1 ≤ run id b by omega)
    obtain ⟨x,g,l⟩ := ih (by omega)
    exact ⟨x,Finset.mem_union.mpr (.inl g),l⟩
  | pow a b ih jh =>
    simp only [run,id_eq] at h
    by_cases v : run id b < 4
    · obtain ⟨x,g,l⟩ := jh v
      exact ⟨x,Finset.mem_union.mpr (.inr g),l⟩
    have z := Nat.le_pow (a:=run id a) (b:=run id b) (by omega)
    obtain ⟨x,g,l⟩ := ih (by omega)
    exact ⟨x,Finset.mem_union.mpr (.inl g),l⟩

theorem coverage (S : Finset ℕ) : covers S ↔ ∃ x ∈ S, x ≤ 3 := by
  constructor
  · intro h
    obtain ⟨k,e,v,u⟩ := h 1
    obtain ⟨x,g,l⟩ := small_input e (by omega)
    exact ⟨x,u g,l⟩
  rintro ⟨x,hx,lx⟩ n
  let a : Tree digits 1 := .atom x 1 ⟨by omega,rfl⟩
  have one : available S 1 1 := by
    have ha : used a ⊆ S := Finset.singleton_subset_iff.mpr hx
    obtain ⟨y,g,ly⟩ : ∃ y : ℕ, run id a = y ∧ y ≤ 3 := ⟨x,rfl,lx⟩
    interval_cases y
    · exact ⟨.fact a,by simp [run,g],ha⟩
    · exact ⟨a,g,ha⟩
    · exact ⟨.der a,by simp only [run,id_eq,g]; decide,ha⟩
    · exact ⟨.der (.der a),by simp only [run,id_eq,g]; decide,ha⟩
  obtain ⟨b,w,u⟩ := one
  induction n with
  | zero => exact ⟨1,.der b,by simp only [run,id_eq,w]; decide,u⟩
  | succ n ih =>
    obtain ⟨j,t,v,f⟩ := ih
    exact ⟨j+1,.add t b,by simp only [run,id_eq,v,w],Finset.union_subset f u⟩

end ThreeFours.Quotient.Letters.Variety
