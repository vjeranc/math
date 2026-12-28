import Proofs.Expressions.Real.MinimumFor91.QuotGap

namespace ThreeFours.NinetyOne.Geo
open Nat hiding log
open QDomain Cancel QDomain.Growth
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {n m k a i j d b : ℕ} {X Y R Z q : ℚ}

theorem first_level (x : Wrote b) (h : b < D 24) : f199 b ∈ [1,3,673,1832] := by
  have step (a : ℕ) : f199 a = f199 (a/199) + a/199 := by
    unfold f199
    rw [Nat.factorization_def _ (by decide : Nat.Prime 199),
      Nat.factorization_def _ (by decide : Nat.Prime 199),
      ← padicValNat_mul_div_factorial a,padicValNat_factorial_mul]
  have z : f199 0=0 := by have := f199_bounds 0; omega
  rcases first_seeds x with rfl|rfl|rfl|rfl|l
  all_goals first | exact (h.not_ge l).elim | skip
  all_goals rw [step,step,step,z]; decide

theorem small_seeds (ha : Wrote a) (hb : Wrote b) (lt : a<b)
    (e : (f199 b:ℤ)-p Y = (↑(2^k:ℕ):ℤ)*f199 a)
    (f : g b - G Y = (↑(2^k:ℕ):ℤ)*g a)
    (y : Digit Y) (ny : 0 ≤ p Y) (hy : p Y < f199 b) (hd : 2 ≤ 2^k) : D 24 ≤ b := by
  by_contra! h
  have r := first_level ha (lt.trans h)
  have s := first_level hb h
  have t : p Y ∈ ([0,1,3,673,1832]:List ℤ) := by
    rcases ny.eq_or_lt with l|l
    · simp [← l]
    obtain ⟨c,i,w⟩ := ray y l
    have le : c < b := by
      rw [w.values.1] at hy
      by_contra! z
      rcases z.eq_or_lt with rfl|u
      · omega
      have := seed_gap hb.1 w.base.1 hb.2 u; omega
    have g := first_level w.base (le.trans h)
    rw [w.values.1]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g ⊢
    omega
  have bnd : k < 11 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    have z := f199_bounds a
    have g := ha.2
    have := Nat.le_mul_of_pos_right (2^k) (show 0 < f199 a by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at s
    omega
  have table : ∀ a ∈ ([1,3,673,1832]:List ℕ), ∀ b ∈ ([1,3,673,1832]:List ℕ),
      ∀ c ∈ ([0,1,3,673,1832]:List ℤ), ∀ u : Fin 11, 2*a < b → 2 ≤ 2^u.val →
      (b:ℤ)-c = (↑(2^u.val:ℕ):ℤ)*a → a=1 ∧ b=3 ∧ c=1 ∧ u.val=1 := by decide +kernel
  obtain ⟨x,z,l,eq⟩ := table _ r _ s _ t ⟨k,bnd⟩ (seed_gap ha.1 hb.1 ha.2 lt).1 hd e
  change k=1 at eq
  subst k
  have a265 : a=265 := by
    have := f199_bounds a
    have := first_seeds ha
    omega
  have b720 : b=720 := by
    have := f199_bounds b
    have := first_seeds hb
    omega
  obtain ⟨c,i,u⟩ := ray y (by omega)
  have g : c=a := by
    have t := u.values.1
    rcases lt_trichotomy c a with j|j|j
    · have := seed_gap u.base.1 ha.1 u.base.2 j; omega
    · exact j
    have := seed_gap ha.1 u.base.1 ha.2 j; omega
  rw [u.values.2.1,g,a265,b720,show Geo.g 265=236 by decide +kernel,
    show Geo.g 720=646 by decide +kernel] at f
  norm_num at f

end ThreeFours.NinetyOne.Geo
