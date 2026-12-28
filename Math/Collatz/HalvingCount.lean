-- Adapted from @vjeranc's A166549 proof and the Left to Solve statement.
-- Consolidated namespaces, added the general first-hit theorem and adapted to Lean 4.34.
-- See LICENSE and NOTICE in this directory.
import Mathlib

/-! Ordinary Collatz trajectories, parity words and the conversion
between the original and accelerated step counts.
The sequence definitions come from @mradon1337's A166549 statement. -/

namespace HalvingCount

/-- One step of the Collatz `3x+1` map. -/
def collatz (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

/-- Number of halving steps among the first `K` steps of the trajectory of `m`. -/
def halvings (m K : ℕ) : ℕ :=
  ((List.range K).filter fun i => (collatz^[i] m) % 2 = 0).length

/-- Number of tripling (`3x+1`) steps among the first `K` steps of the trajectory of `m`. -/
def triplings (m K : ℕ) : ℕ :=
  ((List.range K).filter fun i => (collatz^[i] m) % 2 = 1).length

/-- Each shortcut step accounts for one halving. -/
def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

/-- First j parities in order, starting with the low bit. -/
def word : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1,x => x%2 + 2 * word j (T x)

def oddSteps (x : ℕ) : ℕ → ℕ
| 0 => 0
| k+1 => oddSteps (T x) k + x % 2

lemma oddSteps_concat (x k l : ℕ) :
    oddSteps x (l+k) = oddSteps (T^[k] x) l + oddSteps x k := by
  induction k generalizing x with
  | zero => simp [oddSteps]
  | succ k ih =>
    rw [Nat.add_succ, oddSteps, ih, Function.iterate_succ_apply, oddSteps, add_assoc]

theorem word_lt (j x : ℕ) : word j x < 2 ^ j := by
  induction j generalizing x with
  | zero => simp [word]
  | succ j ih =>
    rw [word, pow_succ]
    have := ih (T x)
    omega

private theorem next_congr (j x y : ℕ) (h : x%2 = y%2) :
    T x ≡ T y [MOD 2^j] ↔ x ≡ y [MOD 2^(j+1)] := by
  have hh : T x ≡ T y [MOD 2^j] ↔ 2*T x ≡ 2*T y [MOD 2^(j+1)] := by
    rw [pow_succ']
    exact ⟨fun h => h.mul_left' 2, Nat.ModEq.mul_left_cancel' (by decide)⟩
  rw [hh]
  by_cases hx : x % 2 = 0
  · have hy : y % 2 = 0 := h.symm.trans hx
    rw [show 2*T x = x by simp only [T, ite_eq_left hx]; omega,
        show 2*T y = y by simp only [T, ite_eq_left hy]; omega]
  · have hy : y % 2 ≠ 0 := fun hy => hx (h.trans hy)
    rw [show 2*T x = 3*x+1 by simp only [T, ite_eq_right hx]; omega,
        show 2*T y = 3*y+1 by simp only [T, ite_eq_right hy]; omega]
    have hc : (2^(j+1)).Coprime 3 := Nat.Coprime.pow_left _ (by decide)
    exact ⟨fun H => Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) H),
      fun H => (H.mul_left 3).add_right 1⟩

theorem word_eq_iff (j x y : ℕ) : word j x = word j y ↔ x ≡ y [MOD 2^j] := by
  induction j generalizing x y with
  | zero => simp [word, Nat.ModEq, Nat.mod_one]
  | succ j ih =>
    rw [word, word]
    constructor
    · intro h
      have hh : x%2 = y%2 := by omega
      exact (next_congr j x y hh).mp ((ih (T x) (T y)).mp (by omega))
    · intro h
      have hh : x%2 = y%2 := Nat.ModEq.of_dvd (dvd_pow_self _ (by omega)) h
      rw [hh, (ih (T x) (T y)).mpr ((next_congr j x y hh).mpr h)]

theorem word_sum (j : ℕ) (g : ℕ → ℝ) :
    (∑ r ∈ Finset.range (2^j), g (word j r)) = ∑ i ∈ Finset.range (2^j), g i := by
  have h : Set.InjOn (word j) ↑(Finset.range (2^j)) := by
    intro x hx y hy he
    change x ∈ Finset.range (2^j) at hx
    change y ∈ Finset.range (2^j) at hy
    have hh := (word_eq_iff _ _ _).mp he
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hx),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] at hh
  have himg : (Finset.range (2^j)).image (word j) = Finset.range (2^j) :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun x _ => Finset.mem_range.mpr (word_lt j x))
      (Finset.card_image_iff.mpr h).ge
  rw [← Finset.sum_image h, himg]

end HalvingCount

/-! ## Returning to the original map and counts -/

namespace HalvingCount

private lemma raw_halves (x k : ℕ) :
    halvings x (k+1) = halvings (collatz x) k + (if x % 2 = 0 then 1 else 0) := by
  unfold halvings
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [Function.comp_def, Function.iterate_succ_apply, Function.iterate_zero_apply]
  by_cases h : x % 2 = 0 <;> simp [h] <;> rfl

private lemma raw_triples (x k : ℕ) :
    triplings x (k+1) = triplings (collatz x) k + (if x % 2 = 1 then 1 else 0) := by
  unfold triplings
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [Function.comp_def, Function.iterate_succ_apply, Function.iterate_zero_apply]
  by_cases h : x % 2 = 1 <;> simp [h] <;> rfl

/-- A compressed step comprises either one halving or one tripling and one halving. -/
private lemma raw_block (x l : ℕ) :
    collatz^[1 + x%2] x = T x ∧
    halvings x (l + (1 + x%2)) = halvings (T x) l + 1 ∧
    triplings x (l + (1 + x%2)) = triplings (T x) l + x%2 := by
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with e | e
  · have c : collatz x = T x := by simp [T, collatz, e]
    rw [e, Nat.add_zero, raw_halves, raw_triples]
    simp [e,c]
  have c : collatz (collatz x) = T x := by
    have h : (3*x+1)%2 = 0 := by omega
    simp [T,collatz,e,h]
  have h : (collatz x)%2 = 0 := by unfold collatz; split <;> omega
  rw [e, ← Nat.add_assoc l, raw_halves, raw_triples, raw_halves, raw_triples]
  refine ⟨c,?_⟩
  simp [e,h,c]

private lemma raw_minimal (x K : ℕ) (hk : collatz^[K] x = 1)
    (hm : ∀ j < K, collatz^[j] x ≠ 1) :
    T^[halvings x K] x = 1 ∧ oddSteps x (halvings x K) = triplings x K ∧
    ∀ z, T^[z] x = 1 → halvings x K ≤ z := by
  induction K using Nat.strong_induction_on generalizing x with
  | h K ih =>
    by_cases h0 : K = 0
    · subst K
      exact ⟨hk,rfl,fun _ _ => Nat.zero_le _⟩
    have h1 : x ≠ 1 := hm 0 (by omega)
    have hb : 1 + x%2 ≤ K := by
      by_contra h
      have : K = 1 := by omega
      subst K
      change collatz x = 1 at hk
      unfold collatz at hk
      split at hk <;> omega
    obtain ⟨l,rfl⟩ : ∃ l, K = l + (1+x%2) := ⟨K-(1+x%2),by omega⟩
    obtain ⟨ht,hh,ho⟩ := raw_block x l
    rw [Function.iterate_add_apply,ht] at hk
    have hm' (j : ℕ) (hj : j < l) : collatz^[j] (T x) ≠ 1 := by
      rw [← ht, ← Function.iterate_add_apply]
      exact hm _ (by omega)
    obtain ⟨h,he,minimal⟩ := ih l (by omega) (T x) hk hm'
    rw [hh,ho,Function.iterate_succ_apply,oddSteps,he]
    refine ⟨h,rfl,?_⟩
    rintro (_|z) hz
    · exact (h1 hz).elim
    · rw [Function.iterate_succ_apply] at hz
      exact Nat.succ_le_succ (minimal z hz)

private lemma lower_path (x k : ℕ) :
    x * 3^(oddSteps x k) ≤ 2^k * T^[k] x := by
  induction k generalizing x with
  | zero => simp [oddSteps]
  | succ k ih =>
    have step : x * 3^(x%2) ≤ 2 * T x := by
      unfold T
      split
      · next h => rw [h,pow_zero]; omega
      · rw [show x % 2 = 1 by omega,pow_one]; omega
    rw [oddSteps,pow_add,pow_succ,Function.iterate_succ_apply]
    calc
      _ = (x * 3^(x%2)) * 3^(oddSteps (T x) k) := by ring
      _ ≤ (2 * T x) * 3^(oddSteps (T x) k) := Nat.mul_le_mul_right _ step
      _ = 2 * (T x * 3^(oddSteps (T x) k)) := by ring
      _ ≤ 2 * (2^k * T^[k] (T x)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ring

/-- A bound for any arrival at 1 holds at the first one too. -/
private lemma earlier_arrival {x h k : ℕ} (hh : T^[h] x = 1) (hk : T^[k] x = 1)
    (hle : h ≤ k) (hub : 2^k < 2*x*3^(oddSteps x k)) :
    2^h < 2*x*3^(oddSteps x h) := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+h := ⟨k-h,by omega⟩
  rw [Function.iterate_add_apply,hh] at hk
  have hlo := lower_path 1 l
  rw [hk,mul_one,one_mul] at hlo
  rw [oddSteps_concat, hh, pow_add, pow_add] at hub
  apply Nat.lt_of_mul_lt_mul_left (a := 3^(oddSteps 1 l))
  calc
    _ ≤ 2^l * 2^h := Nat.mul_le_mul_right _ hlo
    _ < 2*x*(3^(oddSteps 1 l) * 3^(oddSteps x h)) := hub
    _ = _ := by ring

theorem bridge
    (hb : ∀ x : ℕ, 0 < x → (∃ t, T^[t] x = 1) →
      ∃ k : ℕ, T^[k] x = 1 ∧ 2^k < 2*x*3^(oddSteps x k))
    (x K : ℕ) (hx : 0 < x) (hk : collatz^[K] x = 1)
    (hm : ∀ j < K, collatz^[j] x ≠ 1) :
    halvings x K = Nat.clog 2 (x * 3 ^ triplings x K) := by
  obtain ⟨hh,ht,hle⟩ := raw_minimal x K hk hm
  obtain ⟨k,hk',hub⟩ := hb x hx ⟨_,hh⟩
  have up := earlier_arrival hh hk' (hle k hk') hub
  have lo := lower_path x (halvings x K)
  rw [hh,mul_one,ht] at lo
  rw [ht, Nat.mul_assoc] at up
  apply Nat.le_antisymm _ (Nat.clog_le_of_le_pow lo)
  by_contra! h
  have hle' := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [pow_succ'] at hle'
  exact up.not_ge (le_trans (Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)) hle')

end HalvingCount
