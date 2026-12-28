import Math.Shared.FiniteChecks
import Proofs.Expressions.Real.MinimumFor91.ProdCheck

namespace ThreeFours.NinetyOne.Low
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

set_option Elab.async false
def label (x : V) := tag (min x.val (-x).val)
theorem label_neg (x : V) : label (-x) = label x := by rw [label,neg_neg,min_comm,label]

theorem right : ∀ a ∈ mag, ∀ b ∈ mag,
    label ((a:R)+b) = false ∧ label ((a:R)-b) = false ∧ label ((a:R)*b) = false := by
  apply unordered_pairs label_neg
  iterate 3 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

theorem units : ∀ a ∈ mag, Nat.Coprime a M → ∃ d ∈ zi, (a:R)*d = 1 := by
  decide +kernel

theorem fact_right : ∀ a : Fin 132, label ((a.val.factorial : ℕ):R) = false := by
  decide +kernel

variable {x y : ℚ}
theorem unsigned (w : Atom x) : ∃ t ∈ mag, Rep |x| (t:R) := ok.1.digit w

theorem signed (w : Atom x) : ∃ t ∈ mag, Rep x (t:R) ∨ Rep x (- (t:R)) :=
  ok.1.signed w

def Mark (x : ℚ) (c : Bool) : Prop := Marked label x c

theorem Mark.conflict (h : Mark x true) (g : Mark x false) : False :=
  Marked.conflict h g

theorem Mark.of_abs {c : Bool} (h : Mark x c) (e : |y| = |x|) : Mark y c :=
  Marked.of_abs label_neg h e

private theorem table : ∀ a ∈ bases, ∀ n ∈ reps, label (fast a 17 n) = false := by
  iterate 2 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

private theorem fractions : ∀ a ∈ bases, small ((a:R)^2) = true ∧ small ((a:R)^4) = true := by
  decide +kernel

theorem fails {Z u : ℚ} (w : Digit Z) (l : p Z ≤ 0) (e : Rescaled Z |u|) (f : Mark u false) :
    False := by
  obtain ⟨a,ha,hf⟩ := Mark.of_abs (y:=|u|) f (abs_abs _)
  have yes : label a = true := (rootFilter_pass (pass w l e ha)).1
  exact Bool.false_ne_true (hf.symm.trans yes)

theorem power {Z x v u : ℚ} (w : Digit Z) (l : p Z ≤ 0) (f : Stretch Z u)
    (wx : Atom x) (wv : Atom v) (hx : 0 < x) (eq : u^v.den = x^v.num) : False := by
  obtain ⟨r,hr⟩ : ∃ r : V, Rep u r := by
    obtain ⟨t,_,z,_,s,h⟩ := stretch w l f
    exact ⟨_,h⟩
  obtain ⟨yes,roots⟩ := rootFilter_pass (pass w l (.inl f) hr)
  exact ok.1.exclude_power (evaluate := fun a => fast a 17) units reduce_index
    table fractions hr (by rw [label,yes]; decide) roots wx wv hx eq

variable {u : ℚ}
theorem Mark.sum (wx : Atom x) (wy : Atom y) : Mark (x+y) false :=
  ok.1.sum label_neg right wx wy

theorem Mark.mul (wx : Atom x) (wy : Atom y) : Mark (x*y) false :=
  ok.1.mul label_neg right wx wy

theorem Mark.fact (m : ℕ) : Mark m.factorial false :=
  Marked.factorial (by decide : M ∣ Nat.factorial 131) fact_right m

theorem Mark.lit (h : Literal 2 u) : Mark u false :=
  Marked.literal ps (by decide +kernel) h

theorem no_power {Z x v u : ℚ} (w : Digit Z) (l : p Z ≤ 0) (f : Rescaled Z u) (n : 0 < u)
    (wx : Atom x) (wv : Atom v) (hx : 0 < x) (eq : u^v.den = x^v.num) : False := by
  rcases f.orient n with e|e
  · exact power w l e wx wv hx eq
  apply power w l e wx wv.neg hx
  change u⁻¹ ^ v.den = x ^ (-v.num)
  rw [inv_pow,eq,zpow_neg]

end ThreeFours.NinetyOne.Low
