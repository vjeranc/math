import Math.Shared.NaturalExpressions.Increasing
import Mathlib.NumberTheory.FrobeniusNumber

/-! Exact support with arbitrary literal alphabets, uniformly in the prices. -/
namespace ThreeFours.Quotient.Letters
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {L : ℕ → ℕ → Prop} {s n x y k : ℕ}
def Lit (L : ℕ → ℕ → Prop) : Set ℕ := {x | ∃ k, L x k}
def Made (L : ℕ → ℕ → Prop) (n : ℕ) := ∃ k, k ∈ costs L id n

theorem literal (h : x ∈ Lit L) : Made L x := by
  obtain ⟨i,u⟩ := h
  exact ⟨i,.atom _ _ u,rfl⟩

theorem plus (h : Made L x) (g : Made L y) : Made L (x+y) := by
  obtain ⟨i,a,rfl⟩ := h
  obtain ⟨j,b,rfl⟩ := g
  exact ⟨_,.add a b,rfl⟩

theorem tiny (h : s ∈ Lit L) (hs : s ≤ 3) (n : ℕ) : Made L n := by
  obtain ⟨j,g⟩ := h
  have one : Made L 1 := ⟨j,sound (.low g ⟨hs,.inl le_rfl⟩)⟩
  induction n with
  | zero => exact ⟨j,sound (.low g ⟨hs,.inl (by decide)⟩)⟩
  | succ n ih =>
    by_cases hz : n=0
    · subst n; exact one
    exact plus ih one

theorem coprime_D (hs : 1 ≤ s) : Nat.Coprime s (numDerangements s) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  apply Nat.coprime_of_dvd'
  intro p _ h j
  have u := Int.natCast_dvd_natCast.mpr h
  have v := Int.natCast_dvd_natCast.mpr j
  rw [numDerangements_succ] at v
  have pp : (p:ℤ) ∣ (-1:ℤ)^i := by
    have e : (p:ℤ) ∣ (↑i+1 : ℤ)*↑(numDerangements i) :=
      dvd_mul_of_dvd_left (by simpa using u) _
    exact (dvd_sub_right e).mp v
  simpa using Int.natCast_dvd.mp pp

def gap (s : ℕ) := s * numDerangements s - s - numDerangements s

theorem gap_pair (hs : 4 ≤ s) :
    FrobeniusNumber (gap s) {s,numDerangements s} :=
  frobeniusNumber_pair (coprime_D (by omega)) (by omega)
    (lt_trans (by omega : 1 < s) (der_grows hs))

theorem large_D (hs : 4 ≤ s) (hx : s < x) : s * numDerangements s ≤ numDerangements x := by
  induction x, hx using Nat.le_induction with
  | base => exact der_step (by omega)
  | succ n h ih =>
    have f := der_step (n:=n) (by omega)
    have g := Nat.mul_le_mul_right (numDerangements n) (show 1 ≤ n by omega)
    omega

def span (L : ℕ → ℕ → Prop) (s : ℕ) :=
  AddSubmonoid.closure (insert (numDerangements s) (Lit L))

theorem scaled {A : AddSubmonoid ℕ} (h : x ∈ A) (d : x ∣ y) : y ∈ A := by
  obtain ⟨m,rfl⟩ := d
  simpa [smul_eq_mul,Nat.mul_comm] using A.nsmul_mem h m

theorem necessary (h : IsLeast (Lit L) s) (hs : 4 ≤ s) (u : Rise L n k) :
    s ≤ n ∧ n ∈ span L s := by
  have litmem : s ∈ span L s := AddSubmonoid.subset_closure (.inr h.1)
  have der : numDerangements s ∈ span L s := AddSubmonoid.subset_closure (.inl rfl)
  induction u with
  | lit g => exact ⟨h.2 ⟨_,g⟩,AddSubmonoid.subset_closure (.inr ⟨_,g⟩)⟩
  | low g l =>
    have f := h.2 ⟨_,g⟩
    unfold Low at l
    omega
  | fact hx _ ih =>
    exact ⟨ih.1.trans (Nat.lt_factorial_self hx).le,
      scaled litmem (Nat.dvd_factorial (by omega) ih.1)⟩
  | @der x _ hx _ ih =>
    refine ⟨ih.1.trans (der_grows hx).le,?_⟩
    rcases ih.1.eq_or_lt with rfl|e
    · exact der
    have g : gap s < numDerangements x := by
      have p := large_D hs e
      have q := der_grows hx
      unfold gap
      omega
    apply AddSubmonoid.closure_mono (s:={s,numDerangements s}) _
      ((frobeniusNumber_iff.mp (gap_pair hs)).2 _ g)
    intro z hz
    rcases hz with rfl|hz
    · exact .inr h.1
    exact .inl (Set.mem_singleton_iff.mp hz)
  | add _ _ _ _ ih jh => exact ⟨by omega,add_mem ih.2 jh.2⟩
  | @mul a b _ _ ha hb _ _ ih _ =>
    have f := Nat.mul_le_mul_left a (show 1 ≤ b by omega)
    exact ⟨by omega,scaled ih.2 (dvd_mul_right _ _)⟩
  | pow ha hb _ _ ih _ =>
    exact ⟨ih.1.trans (pow_grows ha hb).1.le,
      scaled ih.2 (dvd_pow_self _ (by omega))⟩

theorem sufficient (h : s ∈ Lit L) (g : n ∈ span L s) : n=0 ∨ Made L n := by
  unfold span at g
  induction g using AddSubmonoid.closure_induction with
  | zero => exact .inl rfl
  | mem x hx =>
    right
    rcases hx with rfl|hx
    · obtain ⟨k,u⟩ := h
      exact ⟨k,.der (.atom _ _ u),rfl⟩
    exact literal hx
  | add a b _ _ ih jh =>
    rcases ih with rfl|u
    · simpa using jh
    rcases jh with rfl|v
    · exact .inr (by simpa using u)
    exact .inr (plus u v)

theorem support (h : IsLeast (Lit L) s) (hs : 4 ≤ s) (n : ℕ) :
    Made L n ↔ 0 < n ∧ n ∈ span L s := by
  constructor
  · rintro ⟨k,e,rfl⟩
    obtain ⟨_,_,u⟩ := normalize e
    have g := necessary h hs u
    exact ⟨by omega,g.2⟩
  rintro ⟨hn,g⟩
  exact (sufficient h.1 g).resolve_left (by omega)

theorem multiples (h : IsLeast (Lit L) s) (hs : 4 ≤ s)
    (hm : ∀ x ∈ Lit L, s ∣ x) (n : ℕ) :
    Made L n ↔ 0 < n ∧ n ∈ AddSubmonoid.closure {s,numDerangements s} := by
  rw [support h hs]
  apply and_congr_right
  intro _
  constructor
  · intro hn
    suffices incl : span L s ≤ AddSubmonoid.closure {s,numDerangements s} from incl hn
    apply AddSubmonoid.closure_le.mpr
    intro x g
    rcases g with rfl|g
    · exact AddSubmonoid.subset_closure (.inr rfl)
    exact scaled (AddSubmonoid.subset_closure (.inl rfl)) (hm _ g)
  intro g
  apply AddSubmonoid.closure_mono _ g
  intro x hx
  rcases hx with rfl|hx
  · exact .inr h.1
  exact .inl (Set.mem_singleton_iff.mp hx)

theorem last_gap (h : IsLeast (Lit L) s) (hs : 4 ≤ s)
    (hm : ∀ x ∈ Lit L, s ∣ x) :
    ¬ Made L (gap s) ∧ ∀ n > gap s, Made L n := by
  obtain ⟨u,v⟩ := frobeniusNumber_iff.mp (gap_pair hs)
  exact ⟨fun g => u ((multiples h hs hm _).mp g).2,
     fun n hn => (multiples h hs hm _).mpr ⟨by omega,v n hn⟩⟩

end ThreeFours.Quotient.Letters
