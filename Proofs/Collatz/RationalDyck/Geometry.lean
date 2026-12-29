import Proofs.Collatz.RationalDyck.Statement
import Math.Shared.CollatzStaircase

/-! Recover the exact counts from Stair.E. A cut with h earlier halvings
and v later triple steps forces a full h-by-v rectangle in the diagram. -/
namespace RelaxedCollatz.Dyck
open Move

variable {x y t : ℕ} {w p s : List Move}

theorem Run.reaches (r : Run x w y) : Reaches x y := by
  induction r with
  | nil => exact .refl
  | up _ ih => exact .head (Or.inl rfl) ih
  | @down x _ _ _ ih => exact .head (Or.inr ⟨⟨x, by omega⟩, by omega⟩) ih

theorem Run.append (r : Run x p t) (r' : Run t s y) : Run x (p ++ s) y := by
  induction r with
  | nil => exact r'
  | up _ ih => exact .up (ih r')
  | down _ ih => exact .down (ih r')

theorem Run.split (r : Run x (p ++ s) y) : ∃ t, Run x p t ∧ Run t s y := by
  induction p generalizing x with
  | nil => exact ⟨x, .nil _, r⟩
  | cons m p ih =>
    rw [List.cons_append] at r
    cases r with
    | up r =>
      obtain ⟨t, h, k⟩ := ih r
      exact ⟨t, .up h, k⟩
    | down r =>
      obtain ⟨t, h, k⟩ := ih r
      exact ⟨t, .down h, k⟩

/-- Count-preserving, positive-sign version of Stair.E.path. -/
theorem word_of_stair {P Q z : ℕ} (h : Stair.E P Q z)
    (e : P*(2*x+1) + z = Q*y + 1) :
    ∃ w, Run x w y ∧ P = 3 ^ w.count U ∧ Q = 2 * 2 ^ w.count D := by
  induction h generalizing x y with
  | start =>
    have : x = y := by omega
    subst y
    exact ⟨[], .nil _, by simp⟩
  | up h ih =>
    obtain ⟨w, hw, hp, hq⟩ := ih (x := 3*x+1) (y := y) (by nlinarith only [e])
    exact ⟨U :: w, .up hw, by simp [hp, hq, pow_succ']⟩
  | right h ih =>
    obtain ⟨w, hw, hp, hq⟩ := ih (x := x) (y := 2*y) (by nlinarith only [e])
    refine ⟨w ++ [D], hw.append (.down (.nil _)), ?_⟩
    simp [hp, hq, pow_succ']
  | @col P Q z h ih =>
    obtain ⟨hp, hq, _, hz, hp', _⟩ := h.shape
    have e' : P*x + P + z = Q*y + 1 := by
      have ht := Nat.sub_add_cancel (by omega : 1 ≤ P+2*z)
      nlinarith only [ht,e]
    have hx : x % 2 = 0 := by
      have hm := congrArg (· % 2) e'
      rw [Nat.add_mod, Nat.add_mod (P*x) P, Nat.mul_mod, Nat.add_mod (Q*y), Nat.mul_mod Q] at hm
      rw [show P % 2 = 1 by omega, show Q % 2 = 0 by omega, show z % 2 = 0 by omega] at hm
      omega
    obtain ⟨a, ha⟩ : ∃ a, x = 2*a := ⟨x/2, by omega⟩
    subst x
    obtain ⟨w, hw, hP, hQ⟩ := ih (x := a) (y := y) (by nlinarith only [e'])
    refine ⟨D :: w, .down hw, ?_⟩
    simp [hP, hQ, pow_succ']
  | @row P Q z h ih =>
    obtain ⟨_, _, hq, _, _, hq'⟩ := h.shape
    have e' : 3*(P*(2*x+1)+z) + Q = Q*y + 3 := by
      have ht := Nat.sub_add_cancel (by omega : 2 ≤ Q+3*z)
      nlinarith only [ht,e]
    have hy : y % 3 = 1 := by
      have hm := congrArg (· % 3) e'
      rw [Nat.add_mod, Nat.add_mod (Q*y), Nat.mul_mod Q, Nat.mul_mod 3] at hm
      rcases (show Q % 3 = 1 ∨ Q % 3 = 2 by omega) with h₁ | h₁ <;> rw [h₁] at hm <;> omega
    obtain ⟨a, ha⟩ : ∃ a, y = 3*a+1 := ⟨y/3, by omega⟩
    subst y
    obtain ⟨w, hw, hP, hQ⟩ := ih (x := x) (y := a) (by nlinarith only [e'])
    exact ⟨w ++ [U], hw.append (.up (.nil _)), by simp [hP, hQ, pow_succ']⟩

/-- All the halvings at the end minimize the endpoint for fixed step counts. -/
theorem Run.lower (r : Run x w y) :
    3 ^ w.count U * (2*x+1) ≤ 2 * 2 ^ w.count D * y + 1 := by
  induction r with
  | nil => simp
  | up _ ih =>
    simp only [List.count_cons_self, List.count_cons_of_ne (by decide : U ≠ D), pow_succ]
    nlinarith only [ih]
  | @down x w y _ ih =>
    simp only [List.count_cons_self, List.count_cons_of_ne (by decide : D ≠ U), pow_succ]
    nlinarith only [ih, show 0 < (3:ℕ)^w.count U by positivity]

/-- Square Catalan words with at least one triple step always increase x. -/
theorem Run.square (r : Run x w y) (he : w.count U = w.count D) (hu : 0 < w.count U) :
    x < y := by
  have h := r.lower
  rw [← he] at h
  have h₁ := pow_lt_pow_left₀ (by decide : (2:ℕ) < 3) (by decide) hu.ne'
  have h₂ : 0 < 2 ^ w.count U := by positivity
  by_contra! hxy
  nlinarith only [h, h₁, h₂, Nat.mul_le_mul h₁.le hxy]

/-- Reversing the diagonal inequality forces an even start when both moves occur. -/
theorem Run.below_even (r : Run x w y) (hu : 0 < w.count U) (hd : 0 < w.count D)
    (h : ∀ p s : List Move, w = p ++ s → w.count D * p.count U ≤ w.count U * p.count D) :
    Even x := by
  cases r with
  | nil => simp at hu
  | @up x w y r =>
    have := h [U] w rfl
    simp only [List.count_cons_self, List.count_cons_of_ne (by decide : U ≠ D),
      List.count_nil, zero_add, mul_one, mul_zero] at this hd
    omega
  | @down x _ _ _ => exact ⟨x, by omega⟩

/-- A target divisible by three can only be reached by pure halving. -/
theorem Run.no_triples (r : Run x w y) (h : 3 ∣ y) : w.count U = 0 ∧ 3 ∣ x := by
  induction r with
  | nil => exact ⟨rfl,h⟩
  | up _ ih => have := (ih h).2; omega
  | down _ ih =>
    obtain ⟨hc, hx⟩ := ih h
    exact ⟨by simpa using hc, dvd_mul_of_dvd_right hx _⟩

/-- The weight contributed by the forced rectangle is at most the total weight z/2. -/
theorem rectangle {z : ℕ} (r : Run x (p ++ s) y)
    (e : 3 ^ (p ++ s).count U * (2*x+1) + z = 2 * 2 ^ (p ++ s).count D * y + 1) :
    2 ^ p.count D * 3 ^ s.count U + 1 ≤ z + 2 ^ p.count D + 3 ^ s.count U := by
  obtain ⟨t, hp, hs⟩ := r.split
  simp only [List.count_append, pow_add] at e
  nlinarith only [e, Nat.mul_le_mul_right (3 ^ s.count U) hp.lower,
    Nat.mul_le_mul_left (2 ^ p.count D) hs.lower]

private lemma counts_pos {l : List Move} (h : l ≠ []) : 0 < l.count U ∨ 0 < l.count D := by
  cases l with
  | nil => contradiction
  | cons m l => cases m <;> simp

/-- At every mixed cut the prefix slope is below log₂ 3 and the suffix slope
is above it, counting D per U. Use only integer powers for the comparison. -/
theorem strict_of_small {z : ℕ} (hzpos : 0 < z) (r : Run x w y)
    (e : 3 ^ w.count U * (2*x+1) + z = 2 * 2 ^ w.count D * y + 1)
    (hu : 3*z < 3 ^ w.count U) (hd : 3*z < 2 ^ w.count D) : Strict w := by
  rintro p s rfl hp hs
  have goal_of_cross (hc : p.count D * s.count U < p.count U * s.count D) :
      (p ++ s).count U * p.count D < (p ++ s).count D * p.count U := by
    simp only [List.count_append]
    nlinarith only [hc]
  apply goal_of_cross
  by_cases hh : p.count D = 0
  · have h₁ := (counts_pos hp).resolve_right (by omega)
    have h₂ : 0 < s.count D := by
      by_contra! h
      simp only [List.count_append, hh, Nat.eq_zero_of_le_zero h, zero_add, pow_zero] at hd
      omega
    rw [hh, zero_mul]
    exact Nat.mul_pos h₁ h₂
  by_cases hv : s.count U = 0
  · have h₁ : 0 < p.count U := by
      by_contra! h
      simp only [List.count_append, hv, Nat.eq_zero_of_le_zero h, zero_add, pow_zero] at hu
      omega
    have h₂ := (counts_pos hs).resolve_left (by omega)
    rw [hv, mul_zero]
    exact Nat.mul_pos h₁ h₂
  have h₂ : 2 ≤ 2 ^ p.count D :=
    pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ p.count D by omega)
  have h₃ : 3 ≤ 3 ^ s.count U :=
    pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) (show 1 ≤ s.count U by omega)
  have hz : 2 ^ p.count D * 3 ^ s.count U ≤ 3*z := by
    nlinarith only [rectangle r e, Nat.mul_le_mul_right (3 ^ s.count U) h₂,
      Nat.mul_le_mul_left (2 ^ p.count D) h₃]
  simp only [List.count_append, pow_add] at hu hd
  have hl := (Nat.mul_lt_mul_right (by positivity : 0 < (3:ℕ) ^ s.count U)).mp (hz.trans_lt hu)
  have hr := (Nat.mul_lt_mul_left (by positivity : 0 < (2:ℕ) ^ p.count D)).mp (hz.trans_lt hd)
  have h₁ := pow_lt_pow_left₀ hl (Nat.zero_le _) hv
  have h₂' := pow_le_pow_left₀ (Nat.zero_le _) hr.le (p.count U)
  rw [← pow_mul, ← pow_mul, mul_comm (s.count U), mul_comm (s.count D)] at h₂'
  rw [← pow_mul, ← pow_mul] at h₁
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (h₁.trans_le h₂')

end RelaxedCollatz.Dyck
