import Math.ThreeFours.Dilation
import Math.ThreeFours.Last

/-!
# Translating the two-digit set by one digit

A target-specific argument excludes the inner sum of two radicals. The
remaining projection is independent of the target and applies at any depth.
-/
namespace ThreeFours
open QDomain
set_option autoImplicit false

def NoInnerSum (T : ℕ) : Prop :=
  ∀ ⦃j : ℕ⦄ ⦃x u v : ℝ⦄, Writes 1 x → Irrational x → Writes 1 u → Writes 1 v →
    ((T:ℝ)+x)^(2^j : ℕ) ≠ u+v

namespace A₂
variable {T n k : ℕ} {x y : ℝ}

/-- The outer addends must both be rational once an inner sum is excluded. -/
theorem rational_addends (sc : Schanuel) (pos : 0 < T) (ban : NoInnerSum T)
    (hx : Writes 1 x) (hy : A₂ y) (he : x+y = (T:ℝ)) :
    ∃ a b : ℚ, (a:ℝ) = x ∧ (b:ℝ) = y := by
  have rx : ∃ q : ℚ, (q:ℝ) = x := by
    by_contra ix
    change Irrational x at ix
    obtain ⟨j,f⟩ := hy
    have av : IsAlgebraic ℚ y := by
      rw [show y = (T:ℝ)-x by linarith]
      exact (isAlgebraic_natCast _).sub hx.one_algebraic
    rcases f.radical_or_sum sc (av.pow _) with r|⟨a,b,u,v,g⟩
    · exact ix (hx.one_radical.rational_sum (Radical.of_pow (by positivity) r)
        (r:=T) (by positivity) (by simpa using he)).1
    exact ban (j:=j) hx.neg ix.neg u v (by rw [show (T:ℝ) + -x = y by linarith]; exact g)
  obtain ⟨a,rfl⟩ := rx
  exact ⟨a,T-a,rfl,by push_cast; linarith⟩

theorem translated_cut (sc : Schanuel) (hn : 0 < n) (ban : NoInnerSum (n^(2^k:ℕ)))
    (hx : Writes 1 x) (hy : A₂ y) (e : x+y = (n:ℝ)^(2^k:ℕ)) : Cut n := by
  obtain ⟨a,b,rfl,rfl⟩ := rational_addends sc (by positivity) ban hx hy (by simpa using e)
  exact ⟨a,b,hx,hy.shadow sc,.inl ⟨k,by rw [show a+b=(n:ℚ)^(2^k:ℕ)
    by exact_mod_cast e,abs_of_nonneg (by positivity)]⟩⟩

theorem shift_cut (sc : Schanuel) (hn : 0 < n) (ban : NoInnerSum (n^(2^k:ℕ)))
    (hx : Writes 1 x) (hy : A₂ y) (e : |x+y| = (n:ℝ)^(2^k:ℕ)) : Cut n := by
  rcases abs_choice (x+y) with f|f <;> rw [f] at e
  · exact translated_cut sc hn ban hx hy e
  rw [neg_add] at e
  exact translated_cut sc hn ban hx.neg hy.neg e

/-- Addition and subtraction use translation. Multiplication and both
directions of division use the dilation lemma. -/
theorem arithmetic (sc : Schanuel) (hn : 0 < n) (ban : NoInnerSum (n^(2^k:ℕ)))
    (a : Writes 1 x) (b : A₂ y) (f : Arithmetic x y ((n:ℝ)^(2^k:ℕ))) :
    RationalCases n := by
  have c := dilate (k:=k) sc hn.ne' a.abs b.abs
  rcases f with f|f|f|⟨_,f⟩|⟨_,f⟩
  · exact .inl (shift_cut sc hn ban a b f)
  · rw [sub_eq_add_neg] at f
    exact .inl (shift_cut sc hn ban a b.neg f)
  · rw [abs_mul] at f; exact c (.inl f.symm)
  · rw [abs_div] at f; exact c (.inr (.inl f.symm))
  rw [abs_div] at f; exact c (.inr (.inr f.symm))

end A₂
end ThreeFours
