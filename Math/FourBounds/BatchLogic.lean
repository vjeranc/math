import Math.FourBounds.MainTables
import Math.FourBounds.DivisionTables
import Math.NinetyOne.Reduction

namespace ThreeFours.Batch
open QDomain QDomain.Checks QDomain.Depth NinetyOne
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem exp_residue {n : ℕ} (w : Writes 1 n) : n%10080 ∈ ix := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 265 ≤ n
    · obtain ⟨m,wm,p⟩ := w.origin hn
      have hm := p.input hn
      have lt := (p.bounds hm).2.2
      rcases p with rfl|rfl
      · by_cases hi : 9 ≤ m
        · have d : 10080 ∣ m.factorial :=
            dvd_trans (show 10080 ∣ Nat.factorial 9 by decide) (Nat.factorial_dvd_factorial hi)
          rw [Nat.mod_eq_zero_of_dvd d]
          decide
        have := wm.oneShape.natural.size
        obtain rfl : m = 6 := by omega
        decide
      · rw [der_period 10080 m (by decide) (by decide)]
        exact expClosed _ (ih _ lt wm)
    have := w.oneShape.natural.size
    obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
        n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=6 ∨ n=9 ∨ n=24 := by omega
    all_goals decide

theorem reduce_index {a n : ℕ} (ha : a ∈ bases) (w : Writes 1 n) :
    ∃ k ∈ reps, (a : R)^n = (a : R)^k := by
  by_cases hn : n < 5
  · exact ⟨n,by interval_cases n <;> decide,rfl⟩
  have p : (a : R)^10085 = (a : R)^5 := by
    rw [← Nat.cast_pow,← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ mainChart.M).mpr (periodBase a ha)
  have loop (m : ℕ) (hm : 5 ≤ m) (t : ℕ) :
      (a : R)^(m + 10080*t) = (a : R)^m := by
    induction t with
    | zero => simp
    | succ i ih =>
      rw [show m + 10080*(i+1) = m + 10080*i - 5 + 10085 by omega, pow_add, p,
        ← pow_add,Nat.sub_add_cancel (by omega)]
      exact ih
  have mem : ∀ b ∈ ix, 10080+b ∈ reps := by decide +kernel
  refine ⟨10080+n%10080,mem _ (exp_residue w),?_⟩
  have h := loop n (by omega) 1
  have r := loop (10080+n%10080) (by omega) (n/10080)
  rw [show 10080+n%10080+10080*(n/10080) = n+10080*1 by omega,h] at r
  exact r


theorem unsigned {x : ℚ} (w : Atom x) :
    ∃ a ∈ mainChart.mag, Rep |x| (a:R) := mainChartClosed.digit w

def free (t : R) : Prop :=
  hit t = false ∧ rootHit (t^3) = false ∧ rootHit (t^5) = false ∧ rootHit (t^9) = false
instance : DecidablePred free := fun x => by unfold free; infer_instance

variable {n k : ℕ}
private theorem reduce_power {x u v : ℚ} {r : R} (h : Rep u r) (wx : Atom x)
    (hx : 0 < x) (eq : u^v.den = x^v.num) :
    ∃ a ∈ bases, r^v.den = (a:R)^v.num.natAbs := by
  obtain ⟨a,ma,ha⟩ := unsigned wx
  rw [abs_of_pos hx] at ha
  have hv := h.pow v.den
  rw [eq] at hv
  cases e : v.num with
  | ofNat n =>
    rw [e,Int.ofNat_eq_natCast,zpow_natCast] at hv
    exact ⟨a,List.mem_append_left _ ma,hv.unique (ha.pow n)⟩
  | negSucc n =>
    rw [e,zpow_negSucc] at hv
    have q := (ha.pow (n+1)).mul hv
    rw [mul_inv_cancel₀ (by positivity)] at q
    have one : (a:R)^(n+1) * r^v.den = 1 := q.unique (by simpa using Rep.nat (M:=mainChart.M) 1)
    have unit : IsUnit ((a:R)^(n+1)) :=
      isUnit_of_mul_isUnit_left (y := r^v.den) (by rw [one]; exact isUnit_one)
    have ua := (isUnit_pow_iff (by omega : n+1 ≠ 0)).mp unit
    obtain ⟨d,md,hd⟩ := units a ma ((ZMod.isUnit_iff_coprime _ _).mp ua)
    refine ⟨d,List.mem_append_right _ md,unit.mul_left_cancel ?_⟩
    change (a:R)^(n+1)*r^v.den = (a:R)^(n+1)*(d:R)^(n+1)
    rw [one,← mul_pow,hd,one_pow]


theorem powerBlock {x v u : ℚ} {t : R} (hr : Rep u t) (tr : free t)
    (wx : Atom x) (wv : Atom v) (hx : 0 < x) (eq : u^v.den = x^v.num) : False := by
  obtain ⟨a,ma,p⟩ := reduce_power hr wx hx eq
  rcases QDomain.Sieve.index_shape wv with ⟨d,w⟩|⟨d,b⟩
  · obtain ⟨j,mj,z⟩ := reduce_index ma w
    have q := intPows a ma j mj
    rw [Nat.cast_pow,← z,← p,d,pow_one,tr.1] at q
    contradiction
  · have q : rootHit (t^v.den) = false := by
      rcases d with d|d|d
      · rw [d]; exact tr.2.1
      · rw [d]; exact tr.2.2.1
      · rw [d]; exact tr.2.2.2
    rcases b with b|b
    · rw [p,b,(fracPows a ma).1] at q; contradiction
    rw [p,b,(fracPows a ma).2] at q; contradiction

theorem sumBlock {x y : ℚ} {t : R} (hr : Rep |x+y| t) (tr : free t)
    (a : Atom x) (b : Atom y) : False := by
  obtain ⟨i,mi,xi⟩ := unsigned a
  obtain ⟨j,mj,yj⟩ := unsigned b
  have f := tr.1
  rcases Geo.signs x y with eq|eq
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
theorem MainOK.all (h : MainOK n) (s : ℕ) : free ((n:R)^(2^s:ℕ)) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s < 17
    · rw [← sqIter_eq]; exact h.2 ⟨s,hs⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hs)
    have e := h.1
    rw [sqIter_eq,sqIter_eq] at e
    rw [pow_add,pow_mul,e,← pow_mul,← pow_add]
    exact ih _ (by omega)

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
    noHigh (by omega : 1 < n) (by positivity : 0 < (2:ℕ)^k) hi ⟨hx,(magnitude_digit a).2⟩
      ⟨hy,(magnitude_digit b).2⟩ (Growth.high (magnitude_digit b) hy d) eq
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

theorem Tested.exclude (h : Tested n) : ¬Writes 2 (n:ℝ) := by
  obtain ⟨lo,hi,ne,leaf,mo,do'⟩ := h
  intro w
  have w' : Writes 2 ((n:ℚ):ℝ) := by simpa using w
  obtain ⟨k,u,g,e⟩ := A₂.shadow OAI.NumberTheory.Transcendence.schanuel (w'.surface rfl)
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

theorem Tested.lower (h : Tested n) {j : ℕ} (w : Writes j (n:ℝ)) : 3 ≤ j := by
  have pos := w.positive
  by_contra! e
  obtain rfl|rfl : j = 1 ∨ j = 2 := by omega
  · apply h.exclude
    simpa using w.mul one_digit_one
  exact h.exclude w

#print axioms Tested.lower
end ThreeFours.Batch
