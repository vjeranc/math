import Proofs.Expressions.Real.MinimumFor91.Reduction91

/-! The exact rational inputs to the two obstructions for 91.
The final squaring step keeps membership in the original one-digit set.
This strengthens the coarser Entry conclusion in Cancel.to_entries. -/

namespace ThreeFours.NinetyOne
open QDomain Cancel
set_option autoImplicit false

def Digit (x : ℚ) : Prop := 0 < x ∧ Atom x

def Common : Prop := ∃ (k h : ℕ) (X Y q Q Z : ℚ),
    Digit X ∧ Digit Y ∧ Digit Z ∧ SumData X Y q Q h ∧ Relation ((91:ℚ)^(2^k*h)) Q Z

variable {x a b y t : ℝ}

private theorem rational_iff (f : Factor x y t) (nt : t ≠ 0) (rt : ∃ q : ℚ, (q:ℝ) = t) (m : ℕ) :
    (∃ p : ℚ, (p:ℝ) = x^m) ↔ (∃ q : ℚ, (q:ℝ) = y^m) := by
  obtain ⟨p,hp⟩ := rt
  exact (f.pow m).rat_iff (pow_ne_zero _ nt) ⟨p^m,by rw [Rat.cast_pow,hp]⟩

private theorem powered_digit {j : ℕ} {X : ℚ} (w : Writes 1 x)
    (ix : Irrational (x^(2^j : ℕ))) (eq : (X:ℝ) = x^(2^(j+1) : ℕ)) :
    Digit X := by
  have pos : 0 < (X:ℝ) := by
    rw [eq,pow_succ (2:ℕ) j,pow_mul]
    exact sq_pos_of_ne_zero ix.ne_zero
  exact ⟨by exact_mod_cast pos,by unfold Atom; rw [eq]; exact strip w ix⟩

theorem to_digits {n k : ℕ} (hn : 0 < n) (w : Writes 1 x) (ix : Irrational x)
    (hy : AlignedSum y) (f : Factor x y ((n:ℝ)^(2^k : ℕ))) :
    ∃ (h : ℕ) (X Y q Q Z : ℚ), Digit X ∧ Digit Y ∧ Digit Z ∧
      SumData X Y q Q h ∧ Relation ((n:ℚ)^(2^k*h)) Q Z := by
  obtain ⟨a,b,q,wa,wb,na,nb,e,l,hq⟩ := ordered hy
  have ab : b = a*(q:ℝ) := by rw [hq,mul_div_cancel₀ _ na]
  have ay : y = a*(↑(1+q:ℚ):ℝ) := by rw [Rat.cast_add,Rat.cast_one,mul_add,mul_one,← ab,e]
  have qa : (↑(1+q:ℚ):ℝ) = y/a := by rw [ay,mul_div_cancel_left₀ _ na]
  have n1 := div_ne_zero hy.1.ne_zero na
  have nq : 1+q ≠ 0 := by exact_mod_cast (qa.trans_ne n1)
  have xy := rational_iff f (by positivity) ⟨(n:ℚ)^(2^k : ℕ),by simp⟩
  have ya := rational_iff (show Factor y a (y/a) from .inr (.inl rfl)) n1 ⟨1+q,qa⟩
  have ba := rational_iff (show Factor b a (b/a) from .inr (.inl rfl))
    (div_ne_zero nb na) ⟨q,hq⟩
  obtain ⟨d,prev,Z,ez⟩ := first w ix
  let h := 2^(d+1)
  have iy : Irrational (y^(2^d : ℕ)) := fun r => prev ((xy _).mpr r)
  have ia : Irrational (a^(2^d : ℕ)) := fun r => iy ((ya _).mpr r)
  have ib : Irrational (b^(2^d : ℕ)) := fun r => ia ((ba _).mp r)
  obtain ⟨Q,eq⟩ := (xy h).mp ⟨Z,ez⟩
  obtain ⟨X,ex⟩ := (ya h).mp ⟨Q,eq⟩
  obtain ⟨Y,ey⟩ := (ba h).mpr ⟨X,ex⟩
  have u := powered_digit wa ia ex
  have v := powered_digit wb ib ey
  have z := powered_digit w prev ez
  have ev : Even h := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)
  have s : SumData X Y q Q h := by
    refine ⟨⟨d,rfl⟩,?_,?_,?_,nq⟩
    · have lr : (Y:ℝ) ≤ X := by
        rw [ey,ex,← ev.pow_abs,← ev.pow_abs a]
        exact pow_le_pow_left₀ (abs_nonneg _) l _
      exact_mod_cast lr
    · apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_mul,Rat.cast_pow,ex,ey,ab,mul_pow]
    · apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_mul,Rat.cast_pow,ex,eq,ay,mul_pow]
  refine ⟨h,X,Y,q,Q,Z,u,v,z,s,rational_relation ?_ z.1.ne' (s.qpos u.1).ne'⟩
  rw [ez,eq,Rat.cast_pow,Rat.cast_natCast,pow_mul (n:ℝ) (2^k) h]
  exact f.pow h

/-- The arithmetic argument needs only these two exact obstructions. -/
theorem sharp (w : Writes 3 (91:ℝ)) : Cut 91 ∨ Common := by
  obtain ⟨k,_,_,a,b,f⟩ := reduction w
  rcases project OAI.NumberTheory.Transcendence.schanuel a (b.surface rfl) f with
    cut|⟨l,_,_,u,irr,v,e⟩
  · exact .inl cut
  refine .inr ⟨l,?_⟩
  simpa only [Nat.cast_ofNat] using to_digits (by decide : 0 < 91) u irr v e

end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.sharp
