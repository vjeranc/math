import Math.FourCountBounds.Cover
/-! An integer list can be implicit when only its shifted bits are used. -/
namespace ThreeFours.Tape
set_option autoImplicit false
def values (xs : List V) : List ℕ := xs.map fun x => x.a / x.b

def within (k d : ℕ) (x : V) : Bool :=
  x.k ≤ k && x.a % x.b == 0 && x.a / x.b ≤ d

theorem certify (k d : ℕ) (xs : List V) (ok : xs.all (within k d) = true) :
    Bank k d (values xs) := by
  simp only [List.all_eq_true,within,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  constructor
  · intro n h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨a,b⟩,_⟩ := ok x hx
    exact pad (x.nat (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero b)).symm) a
  intro n h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact (ok x hx).2

#print axioms certify
end ThreeFours.Tape
