import Proofs.Expressions.Real.ThreeFoursReduction.Statement
import Math.ThreeFours.RationalProjection
import Math.ThreeFours.Exclusion
import VerifiedSchanuel

/-!
A necessary and sufficient normal form for every positive integer.
The reverse implication checks the domain guard on real powers
and uses the unary input witnesses retained by the rational projection.
-/
namespace ThreeFours.NormalForms
open QDomain
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {n k i : ℕ} {a b q : ℚ} {x y z : ℝ}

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

end ThreeFours.NormalForms

/-!
For n > 100 the only recursive queries at the original cost concern
strictly smaller inputs of a factorial or a derangement.
-/
namespace ThreeFours.NormalForms
open QDomain
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {n m k : ℕ}

private theorem growth (h : 6 ≤ m) : 3*m^2 < m.factorial := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ]
    have le : 3*(m+1) ≤ 3*m^2 := by nlinarith
    calc
      _ = (m+1)*(3*(m+1)) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (le.trans_lt ih) (by omega)

theorem pred_smaller (h : 5 < n) (p : Pred m n) : m < n := by
  by_contra! e
  have g := growth (m:=m) (by omega)
  have f := (der_bounds (n:=m) (by omega)).1
  have z : n^2 ≤ m^2 := Nat.pow_le_pow_left e _
  rcases p with p|p|p <;> nlinarith

private theorem factPred (h : 100 < n) (e : m.factorial = n^(2^k:ℕ)) : Pred m n := by
  left
  cases k with
  | zero => simpa using e
  | succ k =>
    have u : n ≤ m.factorial := by rw [e]; exact Nat.le_self_pow (by positivity) _
    have big : 2 ≤ m := by
      by_contra! small
      interval_cases m <;> norm_num at u <;> omega
    exact (factorial_not_square big ⟨n^(2^k:ℕ),by rw [e,pow_succ,pow_mul,sq]⟩).elim

private theorem derPred (h : 100 < n) (e : numDerangements m = n^(2^k:ℕ)) : Pred m n := by
  right
  have p : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  have t : (n:ℚ)^(2^k:ℕ) = numDerangements m := by exact_mod_cast e.symm
  rcases Der.depths p t with q|⟨q,_⟩
  · left; exact_mod_cast q.symm
  · right; exact_mod_cast q.symm

private theorem literalPred (h : 100 < n) {x : ℝ}
    (l : Literal 3 x) (t : |x| = (n:ℝ)^(2^k:ℕ)) : n = 444 := by
  have low : 100 < (n:ℝ) := by exact_mod_cast h
  have upper : (n:ℝ) ≤ |x| := by
    rw [t]
    exact le_self_pow₀ (by linarith) (by positivity)
  have xeq : x = 444 := by
    simp only [Literal] at l
    rcases l with ⟨q,_⟩|⟨q,_⟩|⟨_,q⟩
    · omega
    · omega
    rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at upper ⊢ <;> linarith
  rw [xeq,abs_of_pos (by norm_num)] at t
  cases k with
  | zero => norm_num at t; exact_mod_cast t.symm
  | succ k =>
    have z := pow_le_pow_right₀ (show (1:ℝ) ≤ n by linarith)
      (show 2 ≤ (2:ℕ)^(k+1) by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ k+1 by omega))
    nlinarith

/-- Finite descent to queries involving only a last binary split. -/
theorem descent_iff (h : 100 < n) :
    Writes 3 (n:ℝ) ↔ n = 444 ∨ Binary n ∨
      ∃ m : Fin n, Pred m.val n ∧ Writes 3 (m.val:ℝ) := by
  rw [form_iff (by omega : 0 < n)]
  have push {m : ℕ} (p : Pred m n) (w : Writes 3 (m:ℝ)) :
      ∃ a : Fin n, Pred a.val n ∧ Writes 3 (a.val:ℝ) :=
    ⟨⟨m,pred_smaller (by omega) p⟩,p,w⟩
  constructor
  · intro f
    cases f with
    | literal l t => exact .inl (literalPred h l t)
    | fact w e => exact .inr (.inr (push (factPred h e) w))
    | der w e => exact .inr (.inr (push (derPred h e) w))
    | power u v e => exact .inr (.inl (.inr (.inr ⟨_,_,_,u,v,e⟩)))
    | irrational u v i e => exact .inr (.inl (.inr (.inl ⟨_,_,_,u,v,i,e⟩)))
    | split s => exact .inr (.inl (.inl s))
  · rintro (rfl|b|⟨a,p,w⟩)
    · exact .literal (k:=0) (x:=444) (by norm_num [Literal]) (by norm_num)
    · rcases b with b|⟨_,_,_,u,v,i,e⟩|⟨_,_,_,u,v,e⟩
      · exact .split b
      · exact .irrational u v i e
      · exact .power u v e
    · rcases p with p|p|p
      · exact .fact (k:=0) w (by simpa using p)
      · exact .der (k:=0) w (by simpa using p)
      · exact .der (k:=1) w (by simpa using p)

end ThreeFours.NormalForms

namespace Proofs.Expressions.Real.ThreeFoursReduction
open ThreeFours.NormalForms

/-- The two-four projection and the exact three-four reduction, with a
strictly smaller predecessor in the unary cases above 100. -/
theorem proof : Statement :=
  ⟨fun _ => projection_iff, fun _ hn => form_iff hn, fun _ hn => descent_iff hn⟩

#print axioms proof
end Proofs.Expressions.Real.ThreeFoursReduction

/-- Two fours reach a rational target exactly when its projection has a witness. -/
alias ThreeFours.rational_projection_iff_two_fours := ThreeFours.NormalForms.projection_iff

/-- The six possible forms of a positive target written with three fours. -/
alias ThreeFours.writes_three_iff_normal_form := ThreeFours.NormalForms.form_iff

/-- Reduce targets above 100 to the literal, binary or smaller unary cases. -/
alias ThreeFours.writes_three_iff_descent_above_100 := ThreeFours.NormalForms.descent_iff
