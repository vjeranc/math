import Math.FourCountBounds.MainTables
import Math.FourCountBounds.DivisionTables

namespace ThreeFours.Batch
open QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem exp_residue {n : ℕ} (w : Writes 1 n) : n%10080 ∈ ix :=
  exponent_residue (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) expClosed w

theorem reduce_index {a n : ℕ} (ha : a ∈ bases) (w : Writes 1 n) :
    ∃ k ∈ reps, (a : R)^n = (a : R)^k := by
  refine reduce_exponent (by decide : 5 ≤ 10080) ?_ (by decide)
    (by decide +kernel) (exp_residue w)
  rw [show 10080 + 5 = 10085 by rfl]
  exact periodBase a ha

theorem unsigned {x : ℚ} (w : Atom x) :
    ∃ a ∈ mainChart.mag, Rep |x| (a:R) := mainChartClosed.digit w

def free (t : R) : Prop :=
  hit t = false ∧ rootHit (t^3) = false ∧ rootHit (t^5) = false ∧ rootHit (t^9) = false
instance : DecidablePred free := fun x => by unfold free; infer_instance

variable {n k : ℕ}

theorem powerBlock {x v u : ℚ} {t : R} (hr : Rep u t) (tr : free t)
    (wx : Atom x) (wv : Atom v) (hx : 0 < x) (eq : u^v.den = x^v.num) : False :=
  mainChartClosed.exclude_power (evaluate := fun a n => (a:R)^n) (label := hit) (bit := true)
    units reduce_index (cast_power_table intPows) fracPows
    hr (by simp [tr.1]) tr.2 wx wv hx eq

theorem sumBlock {x y : ℚ} {t : R} (hr : Rep |x+y| t) (tr : free t)
    (a : Atom x) (b : Atom y) : False := by
  obtain ⟨i,mi,xi⟩ := unsigned a
  obtain ⟨j,mj,yj⟩ := unsigned b
  have f := tr.1
  rcases SingleDigit.signs x y with eq|eq
  · rw [eq] at hr
    rw [hr.unique (xi.add yj),(blocks i mi j mj).1] at f
    contradiction
  rw [eq] at hr
  rcases abs_choice (|x|-|y|) with z|z
  · rw [z,sub_eq_add_neg] at hr
    rw [hr.unique (xi.add yj.neg),← sub_eq_add_neg,(blocks i mi j mj).2.1] at f
    contradiction
  rw [z,neg_sub,sub_eq_add_neg] at hr
  rw [hr.unique (yj.add xi.neg),← sub_eq_add_neg,(blocks j mj i mi).2.1] at f
  contradiction

def MainOK (n : ℕ) : Prop :=
  sqIter (n:R) 17 = sqIter (n:R) 5 ∧ ∀ i : Fin 17, free (sqIter (n:R) i.val)
instance (n) : Decidable (MainOK n) := by unfold MainOK; infer_instance
theorem MainOK.all (h : MainOK n) (s : ℕ) : free ((n:R)^(2^s:ℕ)) :=
  sqIter_all (by decide : 5 < 17) h.1 h.2 s

def firstOK (x : S) := quotientHit x.val = false
instance : DecidablePred firstOK := fun x => by unfold firstOK; infer_instance
def secondOK (x : T) : Prop :=
  ∀ y ∈ second.mag, y%31 = 0 ∨ memDigit (x*y).val = false
instance : DecidablePred secondOK := fun x => by unfold secondOK; infer_instance
def DivOK (n : ℕ) : Prop := Fibre firstOK (n:S) ∨ Fibre secondOK (n:T)
instance (n) : Decidable (DivOK n) := by unfold DivOK; infer_instance

theorem divBlock (lo : 14 ≤ n) (hi : n ≤ 2000000) (ok : DivOK n)
    {x y : ℚ} (a : Atom x) (b : Atom y) (ny : y ≠ 0)
    (e : |x/y| = (n:ℚ)^(2^k:ℕ)) : False := by
  have pos : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  rw [abs_div] at e
  have hy : 0 < |y| := abs_pos.mpr ny
  have eq := (div_eq_iff hy.ne').mp e
  have hx : 0 < |x| := by rw [eq]; exact mul_pos (pow_pos pos _) hy
  have big (d : Rep |y| (0:ZMod 31)) :=
    noHigh (by omega : 1 < n) (by positivity : 0 < (2:ℕ)^k) hi ⟨hx,(SingleDigit.magnitude_digit a).2⟩
      ⟨hy,(SingleDigit.magnitude_digit b).2⟩ (Growth.high (SingleDigit.magnitude_digit b) hy d) eq
  rcases ok with f|s
  · obtain ⟨i,mi,xi⟩ := firstClosed.digit a
    obtain ⟨j,mj,yj⟩ := firstClosed.digit b
    by_cases z : j%31 = 0
    · have h := yj.project (by decide : 31 ∣ first.M)
      rw [(ZMod.natCast_eq_zero_iff j 31).mpr (Nat.dvd_of_mod_eq_zero z)] at h
      exact big h
    obtain ⟨w,mw,d⟩ := invEq j mj z
    have xq := xi.project (by decide : qm ∣ first.M)
    have yq := yj.project (by decide : qm ∣ first.M)
    rw [eq] at xq
    have m := xq.unique (((Rep.nat n).pow _).mul yq)
    have q := quotBlock i mi w mw
    have ff : quotientHit (((n:S)^(2^k:ℕ)).val) = false := f.all k
    rw [m,mul_assoc,d,mul_one,ff] at q
    contradiction
  obtain ⟨i,mi,xi⟩ := secondClosed.digit a
  obtain ⟨j,mj,yj⟩ := secondClosed.digit b
  rcases s.all k j mj with l|l
  · have h := yj.project (by decide : 31 ∣ second.M)
    rw [(ZMod.natCast_eq_zero_iff j 31).mpr (Nat.dvd_of_mod_eq_zero l)] at h
    exact big h
  · rw [eq] at xi
    have m := xi.unique (((Rep.nat n).pow _).mul yj)
    have f := secondCovered i mi
    rw [m,l] at f
    contradiction

def Tested (n : ℕ) : Prop :=
  14 ≤ n ∧ n ≤ 2000000 ∧ n ≠ 44 ∧ n ∉ unarySet ∧ MainOK n ∧ DivOK n
instance (n) : Decidable (Tested n) := by unfold Tested; infer_instance

theorem Tested.exclude_of_schanuel (h : Tested n) (sc : Schanuel) : ¬Writes 2 (n:ℝ) := by
  obtain ⟨lo,hi,ne,leaf,mo,do'⟩ := h
  intro w
  have w' : Writes 2 ((n:ℚ):ℝ) := by simpa using w
  obtain ⟨k,u,g,e⟩ := A₂.shadow sc (w'.surface rfl)
  rw [Nat.abs_cast] at e
  have hr : Rep |u| ((n:R)^(2^k:ℕ)) := by rw [e]; exact (Rep.nat _).pow _
  have tr := mo.all k
  cases g with
  | lit a => exact noLiteral lo ne a e
  | fact m => rw [Nat.abs_cast] at e; exact noFact lo hi leaf m e
  | der m => rw [Nat.abs_cast] at e; exact noDer lo hi leaf m e
  | sum a b => exact sumBlock hr tr a b
  | mul a b =>
    obtain ⟨i,mi,xi⟩ := unsigned a
    obtain ⟨j,mj,yj⟩ := unsigned b
    rw [abs_mul] at hr
    have f := tr.1
    rw [hr.unique (xi.mul yj),(blocks i mi j mj).2.2] at f
    contradiction
  | div a b ny => exact divBlock lo hi do' a b ny e
  | pow a b pos z eq =>
    rw [abs_of_nonneg z] at hr
    exact powerBlock hr tr a b pos eq

end ThreeFours.Batch
