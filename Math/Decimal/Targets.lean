import Math.Decimal.Seeds

set_option autoImplicit false

namespace ThreeFours.Decimal
open Nat
local notation "D" => numDerangements
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-! Four possible target residues, preserved by squaring. -/
def targets : List ℕ := [284,80656,185168,296354]
structure Goal (n : ℕ) : Prop where
  large : 99 < n
  res : n%M ∈ targets

variable {n a b : ℕ}

theorem Goal.square (h : Goal n) : Goal (n^2) := by
  have c : ∀ t ∈ targets, t^2 % M ∈ targets := by decide
  exact ⟨h.large.trans_le (Nat.le_self_pow (by decide) _),by
    simpa [Nat.pow_mod] using c _ h.res⟩

theorem Goal.props (h : Goal n) : 71 ∣ n ∧ ¬31 ∣ n ∧ ∀ m, D m ≠ n := by
  have test : ∀ t ∈ targets, 71 ∣ t ∧ ¬31 ∣ t ∧
      ∀ j : Fin 22, derMod 22 j.val ≠ t % 22 := by decide +kernel
  obtain ⟨u,v,z⟩ := test _ h.res
  unfold M at u v z
  refine ⟨by omega,by omega,?_⟩
  rintro m rfl
  apply z ⟨m%22,by omega⟩
  rw [Nat.mod_mod_of_dvd _ (by decide)]
  exact (der_period _ _ (by decide) (by decide)).symm

theorem Goal.no_fact (t : Goal n) (m : ℕ) : m.factorial ≠ n := by
  rintro rfl
  have h := (Nat.Prime.dvd_factorial (show Nat.Prime 71 by decide)).mp t.props.1
  exact t.props.2.1 (Nat.dvd_factorial (by decide) (by omega))

/-- Magnitudes after clearing the decimal and repeating denominators. -/
def marks : List ℕ := eval% ((([0,1,2,3] ++ states).map (fun i => (90*i)%M) ++
  (List.range 10).map (fun d => 10*d) ++ (List.range 11).map (fun d => 9*d)).eraseDups)

-- Only membership and nonmembership on the queried residues matter.
private def bitmap : ℕ := eval% (marks.foldl (fun u i => u ||| (1 <<< i)) 0)
private def seen (a : ℕ) := bitmap.testBit a

private theorem separate : ∀ t ∈ targets, ∀ a ∈ marks, ∀ b ∈ marks,
    (a+b)%M ≠ (90*t)%M ∧ (a+90*t)%M ≠ b%M := by
  have pos : ∀ b ∈ marks, b < M ∧ seen b = true := by decide +kernel
  have neg : ∀ t ∈ targets, ∀ a ∈ marks,
      seen ((90*t%M + M - a)%M) = false ∧ seen ((a+90*t)%M) = false := by decide +kernel
  intro t ht a ha b hb
  obtain ⟨la,_⟩ := pos _ ha
  obtain ⟨lb,yes⟩ := pos _ hb
  obtain ⟨u,v⟩ := neg _ ht _ ha
  constructor
  · intro e
    rw [← e,show ((a+b)%M + M - a)%M = b by unfold M at *; omega,yes] at u
    contradiction
  intro e
  rw [e,Nat.mod_eq_of_lt lb,yes] at v
  contradiction

theorem Goal.no_sum (h : Goal n) (u : a%M ∈ marks) (v : b%M ∈ marks) :
    a+b ≠ 90*n ∧ a+90*n ≠ b := by
  obtain ⟨r,s⟩ := separate _ h.res _ u _ v
  constructor
  · intro e; exact r (((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).trans
      ((show a+b ≡ 90*n [MOD M] by rw [e]).trans ((Nat.mod_modEq _ _).mul_left 90).symm))
  intro e; exact s (((Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_left 90)).trans
    ((show a+90*n ≡ b [MOD M] by rw [e]).trans (Nat.mod_modEq _ _).symm))

end ThreeFours.Decimal
