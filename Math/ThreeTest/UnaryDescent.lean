import Math.ThreeTest.ThreeForms
import Math.ThreeFours.Exclusion

/-!
For n > 100 the only recursive queries at the original cost concern
strictly smaller inputs of a factorial or a derangement.
-/
namespace ThreeFours.ThreeTest
open QDomain
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {n m k : ℕ}

def Binary (n : ℕ) : Prop :=
  Split n ∨
  (∃ (k : ℕ) (x y : ℝ), Writes 1 x ∧ Writes 2 y ∧ Irrational x ∧
       x + y = (n:ℝ)^(2^k:ℕ)) ∨
  (∃ (k : ℕ) (x y : ℝ), Writes 1 x ∧ Writes 2 y ∧
      (|x|^y = (n:ℝ)^(2^k:ℕ) ∨ |y|^x = (n:ℝ)^(2^k:ℕ)))

def Pred (m n : ℕ) : Prop :=
  m.factorial = n ∨ numDerangements m = n ∨ numDerangements m = n^2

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

#print axioms descent_iff
end ThreeFours.ThreeTest
