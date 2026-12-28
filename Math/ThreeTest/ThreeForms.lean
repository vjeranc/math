import Math.ThreeTest.RealReduction
import VerifiedSchanuel

/-!
A necessary and sufficient normal form for every positive integer.
The reverse implication checks the domain guard on real powers
and uses the unary input witnesses retained by the rational projection.
-/
namespace ThreeFours.ThreeTest
open QDomain
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {n k i : ℕ} {a b q : ℚ} {x y z : ℝ}

theorem Inner.writes (g : Inner q) : Writes 2 (q:ℝ) := by
  cases g with
  | lit t => exact .lit t
  | fact _ w => rw [Rat.cast_natCast]; exact w.fact
  | der _ w => rw [Rat.cast_natCast]; exact w.der
  | sum u v => rw [Rat.cast_add]; exact u.real.add v.real
  | mul u v => rw [Rat.cast_mul]; exact u.real.mul v.real
  | div u v e => rw [Rat.cast_div]; exact u.real.div v.real (by exact_mod_cast e)
  | @pow a b _ u v ha hc e =>
    have pos := (Rat.cast_pos (K := ℝ)).mpr ha
    have eq : (q:ℝ) = (a:ℝ)^(b:ℝ) := by
      apply (pow_left_inj₀ (Rat.cast_nonneg.mpr hc) (Real.rpow_nonneg pos.le _)
        b.den_pos.ne').mp
      rw [clear_rpow pos.le]
      exact_mod_cast e
    rw [eq]
    simpa only [abs_of_pos pos] using u.real.pow v.real (.inl pos)

theorem descend (h : Writes i (x^(2^k:ℕ))) (hx : 0 ≤ x) : Writes i x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,pow_mul] at h
    apply ih
    simpa only [Real.sqrt_sq (pow_nonneg hx (2^k:ℕ))] using h.sqrt (sq_nonneg _)

theorem projection_iff : Projection q ↔ Writes 2 (q:ℝ) := by
  constructor
  · rintro ⟨j,u,g,e⟩
    have w := g.writes.abs
    rw [← Rat.cast_abs,e,Rat.cast_pow,Rat.cast_abs] at w
    have d := descend w (abs_nonneg _)
    rcases abs_choice (q:ℝ) with f|f
    · rwa [f] at d
    rw [f] at d
    simpa using d.neg
  exact fun w => (surface w rfl).shadow OAI.NumberTheory.Transcendence.schanuel

/-- After removing signs and roots, leave only these six possibilities. -/
inductive Form (n : ℕ) : Prop where
  | literal {k : ℕ} {x : ℝ} : Literal 3 x → |x| = (n:ℝ)^(2^k:ℕ) → Form n
  | fact {k m : ℕ} : Writes 3 (m:ℝ) → m.factorial = n^(2^k:ℕ) → Form n
  | der {k m : ℕ} : Writes 3 (m:ℝ) → numDerangements m = n^(2^k:ℕ) → Form n
  | power {k : ℕ} {x y : ℝ} : Writes 1 x → Writes 2 y →
      (|x|^y = (n:ℝ)^(2^k:ℕ) ∨ |y|^x = (n:ℝ)^(2^k:ℕ)) → Form n
  | irrational {k : ℕ} {x y : ℝ} : Writes 1 x → Writes 2 y → Irrational x →
      x + y = (n:ℝ)^(2^k:ℕ) → Form n
  | split : Split n → Form n

theorem shift (u : Writes 1 x) (v : Writes 2 y) (e : x+y = (n:ℝ)^(2^k:ℕ)) :
    Form n := by
  by_cases ix : Irrational x
  · exact .irrational u v ix e
  obtain ⟨r,rfl⟩ := not_not.mp ix
  let t : ℚ := (n:ℚ)^(2^k:ℕ)
  have f : ((t-r:ℚ):ℝ) = y := by unfold t; push_cast; linarith
  have b : Projection (t-r) := projection_iff.mpr (f.symm ▸ v)
  refine .split (.inl ⟨r,t-r,u,b,.inl ⟨k,?_⟩⟩)
  rw [add_sub_cancel,abs_of_nonneg (by unfold t; positivity)]

theorem shiftAbs (u : Writes 1 x) (v : Writes 2 y) (e : |x+y| = (n:ℝ)^(2^k:ℕ)) :
    Form n := by
  rcases abs_choice (x+y) with f|f <;> rw [f] at e
  · exact shift u v e
  rw [neg_add] at e
  exact shift u.neg v.neg e

theorem lastStep (hn : 0 < n) (u : Writes 1 x) (v : Writes 2 y)
    (e : Last x y ((n:ℝ)^(2^k:ℕ))) : Form n := by
  have c := dilate (k:=k) OAI.NumberTheory.Transcendence.schanuel hn.ne' u.abs
    (surface v.abs rfl)
  rcases e with (f|f|f|⟨_,f⟩|⟨_,f⟩)|f
  · exact shiftAbs u v f
  · rw [sub_eq_add_neg] at f
    exact shiftAbs u v.neg f
  · rw [abs_mul] at f; exact .split (c (.inl f.symm))
  · rw [abs_div] at f; exact .split (c (.inr (.inl f.symm)))
  · rw [abs_div] at f; exact .split (c (.inr (.inr f.symm)))
  exact .power u v f

theorem reorder {j : ℕ} (hn : 0 < n) (u : Writes i x) (v : Writes j y) (h : i+j=3)
    (e : Last x y ((n:ℝ)^(2^k:ℕ))) : Form n := by
  have := u.positive
  have := v.positive
  rcases show (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact lastStep hn u v e
  apply lastStep (k:=k) hn v u
  unfold Last Arithmetic at *
  rw [add_comm y x,abs_sub_comm y x,mul_comm y x]
  tauto

theorem reduce (hn : 0 < n) (w : Writes i z) :
    i = 3 → ∀ k : ℕ, |z| = (n:ℝ)^(2^k:ℕ) → Form n := by
  induction w with
  | lit h => rintro rfl k e; exact .literal h e
  | neg _ ih => intro he k e; exact ih he k (by simpa using e)
  | sqrt _ hx ih =>
    intro he k e
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at e
    exact ih he (k+1) (by rw [pow_succ (2:ℕ),pow_mul,← e,Real.sq_sqrt hx,abs_of_nonneg hx])
  | fact u =>
    rintro rfl k e
    rw [Nat.abs_cast] at e
    exact .fact (k:=k) u (by exact_mod_cast e)
  | der u =>
    rintro rfl k e
    rw [Nat.abs_cast] at e
    exact .der (k:=k) u (by exact_mod_cast e)
  | add u v _ _ => intro h k e; exact reorder hn u v h (.inl (.inl e))
  | sub u v _ _ => intro h k e; exact reorder hn u v h (.inl (.inr (.inl e)))
  | mul u v _ _ => intro h k e; exact reorder hn u v h (.inl (.inr (.inr (.inl e))))
  | div u v ne _ _ => intro h k e; exact reorder hn u v h (.inl (.inr (.inr (.inr (.inl ⟨ne,e⟩)))))
  | pow u v _ _ _ =>
    intro h k e
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at e
    exact reorder hn u v h (.inr (.inl e))

theorem outer_write (h : Outer n q) (w : Writes 3 (q:ℝ)) : Writes 3 (n:ℝ) := by
  obtain ⟨j,e⟩ := h
  have b := w.abs
  rw [← Rat.cast_abs,e,Rat.cast_pow,Rat.cast_natCast] at b
  exact descend b (by positivity)

theorem split_write (hn : 0 < n) (h : Split n) : Writes 3 (n:ℝ) := by
  rcases h with ⟨a,b,u,v,t⟩|⟨j,x,y,wx,ix,wy,e⟩
  · have w := projection_iff.mp v
    have nz {q : ℚ} (r : Outer n q) : q ≠ 0 := by
      obtain ⟨j,e⟩ := r
      rintro rfl
      rw [abs_zero] at e
      exact (by positivity : 0 < (n:ℚ)^(2^j:ℕ)).ne e
    rcases t with r|r|r|r
    · exact outer_write r (by rw [Rat.cast_add]; exact u.real.add w)
    · exact outer_write r (by rw [Rat.cast_mul]; exact u.real.mul w)
    · exact outer_write r (by rw [Rat.cast_div]; exact u.real.div w (by exact_mod_cast (div_ne_zero_iff.mp (nz r)).2))
    exact outer_write r (by rw [Rat.cast_div]; exact w.div u.real (by exact_mod_cast (div_ne_zero_iff.mp (nz r)).2))
  · have w : Writes 2 y := by
      obtain ⟨_,a,b,u,v,_,_,f,_⟩ := wy
      rw [f]; exact u.add v
    have ny := wy.1.ne_zero
    apply descend (k:=j) _ (by positivity)
    rcases e with r|r|r <;> rw [r]
    · exact wx.mul w
    · exact wx.div w ny
    · exact w.div wx ix.ne_zero

theorem form_iff (hn : 0 < n) : Writes 3 (n:ℝ) ↔ Form n := by
  refine ⟨fun w => reduce hn w rfl 0 (by simp),?_⟩
  intro h
  cases h with
  | @literal j x s e => exact descend (e ▸ (Writes.lit s).abs) (by positivity)
  | @fact j m u e =>
    have w := u.fact
    rw [e,Nat.cast_pow] at w
    exact descend w (by positivity)
  | @der j m u e =>
    have w := u.der
    rw [e,Nat.cast_pow] at w
    exact descend w (by positivity)
  | @power j x y u v e =>
    apply descend (k:=j) _ (by positivity)
    rcases e with e|e
    · rw [← e]
      simpa only [abs_of_nonneg (abs_nonneg x)] using u.abs.pow v (by
        rcases (abs_nonneg x).eq_or_lt with f|f
        · right; left
          exact ⟨f.symm,by by_contra! h; rw [← f,Real.zero_rpow h.ne] at e; exact (by positivity : 0 < (n:ℝ)^(2^j:ℕ)).ne e⟩
        exact .inl f)
    · rw [← e]
      simpa only [abs_of_nonneg (abs_nonneg y)] using v.abs.pow u (by
        rcases (abs_nonneg y).eq_or_lt with f|f
        · right; left
          exact ⟨f.symm,by by_contra! h; rw [← f,Real.zero_rpow h.ne] at e; exact (by positivity : 0 < (n:ℝ)^(2^j:ℕ)).ne e⟩
        exact .inl f)
  | @irrational j x y u v _ e => exact descend (e ▸ u.add v) (by positivity)
  | split h => exact split_write hn h

#print axioms projection_iff
#print axioms form_iff
end ThreeFours.ThreeTest
