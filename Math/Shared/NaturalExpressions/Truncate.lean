import Math.Shared.NaturalExpressions.Tree
import Math.Shared.NaturalExpressions.Classification
/-! An exact finite-state solution of the natural grammar with +, ×, power,
    factorial and derangement, for arbitrary literal costs and all budgets. -/
namespace ThreeFours.Quotient
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {L : ℕ → ℕ → Prop} {t k n : ℕ}

def cap (t n : ℕ) := min t n

theorem finite_run (t : ℕ) (e : Tree L k) : run (cap t) e ≤ t := by
  cases e <;> simp only [run,cap,min_le_left]

theorem cap_exact (ht : 4 ≤ t) (e : Tree L k) :
    Tail t 1 (run id e) (run (cap t) e) := by
  have trim (x : ℕ) : Tail t 1 x (cap t x) := by
    rcases le_total x t with h|h
    · exact .inl (min_eq_right h).symm
    rw [cap,min_eq_left h]
    exact .inr ⟨h,le_refl _,by simp [Nat.ModEq,Nat.mod_one]⟩
  have f := (fact_iff (t:=t) (by decide : 0 < 1)).mpr (one_dvd _)
  have d := (der_iff (t:=t) (by decide : 0 < 1)).mpr ⟨.inr ht,.inl rfl⟩
  have p := (power_iff (t:=t) (by decide : 0 < 1)).mpr
    (by intros; simp [Nat.ModEq,Nat.mod_one])
  induction e with
  | atom x k h => exact trim x
  | fact a ih => exact (f _ _ ih).trans (trim _)
  | der a ih => exact (d _ _ ih).trans (trim _)
  | pow a b ih jh => exact (p _ _ _ _ ih jh).trans (trim _)
  | add a b ih jh =>
    have u : Tail t 1 (run (cap t) a + run id b) (run (cap t) a + run (cap t) b) := by
      simpa only [add_comm _ (run (cap t) a)] using jh.add (run (cap t) a)
    exact ((ih.add _).trans u).trans (trim _)
  | mul a b ih jh =>
    have u : Tail t 1 (run (cap t) a * run id b) (run (cap t) a * run (cap t) b) := by
      simpa only [mul_comm _ (run (cap t) a)] using jh.mul (run (cap t) a)
    exact ((ih.mul _).trans u).trans (trim _)

theorem exact_costs (L : ℕ → ℕ → Prop) (ht : 4 ≤ t) (hn : n < t) :
    costs L id n = costs L (cap t) n := by
  ext j
  have key (e : Tree L j) : run id e = n ↔ run (cap t) e = n := by
    have := cap_exact ht e
    unfold Tail at this
    omega
  exact exists_congr key

theorem exact_minimum (L : ℕ → ℕ → Prop) (ht : 4 ≤ t) (hn : n < t) :
    IsLeast (costs L id n) k ↔ IsLeast (costs L (cap t) n) k := by
  rw [exact_costs L ht hn]

end ThreeFours.Quotient
