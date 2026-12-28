import Math.ThreeFours.TwoDigit

/-!
# Common rational powers of one-digit radicals

All three irrational inputs first become rational at the same squaring step.
The exact result keeps their one-digit witnesses. The valuation argument
needs only the corresponding entries in the unary classification.
-/
set_option autoImplicit false
namespace ThreeFours.Cancel

structure SumData (X Y q Q : ℚ) (h : ℕ) : Prop where
  dyadic : ∃ j : ℕ, h = 2^(j+1)
  order : Y ≤ X
  ratio : X * q^h = Y
  total : X * (1+q)^h = Q
  nz : 1+q ≠ 0

namespace SumData
variable {X Y q Q : ℚ} {h : ℕ}

theorem even (s : SumData X Y q Q h) : Even h := by
  obtain ⟨j,rfl⟩ := s.dyadic
  exact Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)

theorem pos (s : SumData X Y q Q h) : 0 < h := by
  obtain ⟨j,rfl⟩ := s.dyadic
  positivity

theorem qpos (s : SumData X Y q Q h) (hx : 0 < X) : 0 < Q := by
  rw [← s.total,← s.even.pow_abs]
  exact mul_pos hx (pow_pos (abs_pos.mpr s.nz) _)

end SumData

def Relation (U Q Z : ℚ) : Prop := U = Q*Z ∨ Q = U*Z ∨ Z = U*Q

/-- A positive rational that is writable with one four. -/
def PositiveDigit (x : ℚ) : Prop := 0 < x ∧ Atom x

variable {x a b y t : ℝ}

theorem first (w : Writes 1 x) (ix : Irrational x) :
    ∃ j : ℕ, Irrational (x^(2^j : ℕ)) ∧ ∃ q : ℚ, (q:ℝ) = x^(2^(j+1) : ℕ) := by
  obtain ⟨k,hk⟩ := w.one_dyadic
  induction k with
  | zero => simp only [pow_zero,pow_one] at hk; exact (ix hk).elim
  | succ k ih =>
    by_cases ii : Irrational (x^(2^k : ℕ))
    · exact ⟨k,ii,hk⟩
    · exact ih (not_not.mp ii)

theorem strip (w : Writes 1 x) {j : ℕ} (ix : Irrational (x^(2^j : ℕ))) :
    Writes 1 (x^(2^(j+1) : ℕ)) := by
  rw [pow_succ (2:ℕ) j,pow_mul]
  apply Writes.one_square _ ix
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ (2:ℕ) j,pow_mul] at ix ⊢
    have prev : Irrational (x^(2^j : ℕ)) := by
      rintro ⟨q,hq⟩
      exact ix ⟨q^2,by rw [Rat.cast_pow,hq]⟩
    exact (ih prev).one_square prev

private theorem powers (f : Factor x y t) (nt : t ≠ 0) (rt : ∃ q : ℚ, (q:ℝ) = t) (m : ℕ) :
    (∃ p : ℚ, (p:ℝ) = x^m) ↔ (∃ q : ℚ, (q:ℝ) = y^m) := by
  obtain ⟨p,hp⟩ := rt
  exact (f.pow m).rat_iff (pow_ne_zero _ nt) ⟨p^m,by rw [Rat.cast_pow,hp]⟩

theorem rational_relation {Z Q U : ℚ} (f : Factor (Z:ℝ) (Q:ℝ) (U:ℝ))
    (nz : Z ≠ 0) (nq : Q ≠ 0) : Relation U Q Z := by
  rcases f with r|r|r
  · left; rw [mul_comm]; exact_mod_cast r
  · right; right
    exact ((eq_div_iff nq).mp (by exact_mod_cast r : U = Z/Q)).symm
  · right; left
    exact ((eq_div_iff nz).mp (by exact_mod_cast r : U = Q/Z)).symm

theorem ordered (hy : AlignedSum y) :
    ∃ (a b : ℝ) (q : ℚ), Writes 1 a ∧ Writes 1 b ∧ a ≠ 0 ∧ b ≠ 0 ∧
      y = a+b ∧ |b| ≤ |a| ∧ (q:ℝ) = b/a := by
  obtain ⟨_,a,b,ha,hb,ia,ib,e,q,hq⟩ := hy
  rcases le_total |b| |a| with l|l
  · exact ⟨a,b,q⁻¹,ha,hb,ia.ne_zero,ib.ne_zero,e,l,by rw [Rat.cast_inv,hq,inv_div]⟩
  · exact ⟨b,a,q,hb,ha,ib.ne_zero,ia.ne_zero,e.trans (add_comm _ _),l,hq⟩

private theorem powered_digit {j : ℕ} {X : ℚ} (w : Writes 1 x)
    (ix : Irrational (x^(2^j : ℕ))) (eq : (X:ℝ) = x^(2^(j+1) : ℕ)) :
    PositiveDigit X := by
  have pos : 0 < (X:ℝ) := by
    rw [eq,pow_succ (2:ℕ) j,pow_mul]
    exact sq_pos_of_ne_zero ix.ne_zero
  exact ⟨by exact_mod_cast pos,by unfold Atom; rw [eq]; exact strip w ix⟩

theorem to_digits {n k : ℕ} (hn : 0 < n) (w : Writes 1 x) (ix : Irrational x)
    (hy : AlignedSum y) (f : Factor x y ((n:ℝ)^(2^k : ℕ))) :
    ∃ (h : ℕ) (X Y q Q Z : ℚ), PositiveDigit X ∧ PositiveDigit Y ∧ PositiveDigit Z ∧
      SumData X Y q Q h ∧ Relation ((n:ℚ)^(2^k*h)) Q Z := by
  obtain ⟨a,b,q,wa,wb,na,nb,e,l,hq⟩ := ordered hy
  have ab : b = a*(q:ℝ) := by rw [hq,mul_div_cancel₀ _ na]
  have ay : y = a*(↑(1+q:ℚ):ℝ) := by rw [Rat.cast_add,Rat.cast_one,mul_add,mul_one,← ab,e]
  have qa : (↑(1+q:ℚ):ℝ) = y/a := by rw [ay,mul_div_cancel_left₀ _ na]
  have n1 := div_ne_zero hy.1.ne_zero na
  have nq : 1+q ≠ 0 := by exact_mod_cast (qa.trans_ne n1)
  have xy := powers f (by positivity) ⟨(n:ℚ)^(2^k : ℕ),by simp⟩
  have ya := powers (show Factor y a (y/a) from .inr (.inl rfl)) n1 ⟨1+q,qa⟩
  have ba := powers (show Factor b a (b/a) from .inr (.inl rfl))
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

theorem to_entries {n k : ℕ} (hn : 0 < n) (w : Writes 1 x) (ix : Irrational x)
    (hy : AlignedSum y) (f : Factor x y ((n:ℝ)^(2^k : ℕ))) :
    ∃ (h i j m : ℕ) (X Y q Q Z : ℚ), Entry i X ∧ Entry j Y ∧ Entry m Z ∧
      SumData X Y q Q h ∧ Relation ((n:ℚ)^(2^k*h)) Q Z := by
  obtain ⟨h,X,Y,q,Q,Z,u,v,z,s,r⟩ := to_digits hn w ix hy f
  obtain ⟨i,hi⟩ := entry_of_write u.2.real u.1
  obtain ⟨j,hj⟩ := entry_of_write v.2.real v.1
  obtain ⟨m,hm⟩ := entry_of_write z.2.real z.1
  exact ⟨h,i,j,m,X,Y,q,Q,Z,hi,hj,hm,s,r⟩

end ThreeFours.Cancel
