import Proofs.Expressions.Real.MinimumFor91.ProdCheck

namespace ThreeFours.NinetyOne.Low
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

set_option Elab.async false
def label (x : V) := tag (min x.val (-x).val)
theorem label_neg (x : V) : label (-x) = label x := by rw [label,neg_neg,min_comm,label]

private theorem sums : ∀ a ∈ mag, ∀ b ∈ mag, label ((a:R)+b) = false := by decide +kernel
private theorem differences : ∀ a ∈ mag, ∀ b ∈ mag, label ((a:R)-b) = false := by decide +kernel
private theorem products : ∀ a ∈ mag, ∀ b ∈ mag, label ((a:R)*b) = false := by decide +kernel

theorem right : ∀ a ∈ mag, ∀ b ∈ mag,
    label ((a:R)+b) = false ∧ label ((a:R)-b) = false ∧ label ((a:R)*b) = false :=
  fun a h b g => ⟨sums a h b g,differences a h b g,products a h b g⟩

theorem units : ∀ a ∈ mag, Nat.Coprime a M → ∃ d ∈ zi, (a:R)*d = 1 := by
  decide +kernel

theorem fact_right : ∀ a : Fin 132, label ((a.val.factorial : ℕ):R) = false := by
  decide +kernel

variable {x y : ℚ}
theorem unsigned (w : Atom x) : ∃ t ∈ mag, Rep |x| (t:R) := ok.1.digit w

theorem signed (w : Atom x) : ∃ t ∈ mag, Rep x (t:R) ∨ Rep x (- (t:R)) := by
  obtain ⟨t,tm,h⟩ := unsigned w
  refine ⟨t,tm,?_⟩
  rcases abs_choice x with e|e
  · exact Or.inl (e ▸ h)
  · right; simpa only [e,neg_neg] using h.neg

def Mark (x : ℚ) (c : Bool) : Prop := ∃ a : R, Rep x a ∧ label a = c

theorem Mark.conflict (h : Mark x true) (g : Mark x false) : False := by
  obtain ⟨_,u,c⟩ := h
  obtain ⟨_,v,d⟩ := g
  rw [u.unique v,d] at c
  contradiction

theorem Mark.of_abs {c : Bool} (h : Mark x c) (e : |y| = |x|) : Mark y c := by
  rcases abs_eq_abs.mp e with rfl|rfl
  · exact h
  obtain ⟨a,u,v⟩ := h
  exact ⟨-a,u.neg,by rw [label_neg,v]⟩

private theorem table : ∀ a ∈ bases, ∀ n ∈ reps, label (fast a 17 n) = false := by
  decide +kernel

private theorem fractions : ∀ a ∈ bases, small ((a:R)^2) = true ∧ small ((a:R)^4) = true := by
  decide +kernel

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
    have one : (a:R)^(n+1) * r^v.den = 1 := q.unique (by simpa using Rep.nat (M:=M) 1)
    have unit : IsUnit ((a:R)^(n+1)) :=
      isUnit_of_mul_isUnit_left (y := r^v.den) (by rw [one]; exact isUnit_one)
    have ua := (isUnit_pow_iff (by omega : n+1 ≠ 0)).mp unit
    obtain ⟨d,md,hd⟩ := units a ma ((ZMod.isUnit_iff_coprime _ _).mp ua)
    refine ⟨d,List.mem_append_right _ md,unit.mul_left_cancel ?_⟩
    change (a:R)^(n+1)*r^v.den = (a:R)^(n+1)*(d:R)^(n+1)
    rw [one,← mul_pow,hd,one_pow]


theorem fails {Z u : ℚ} (w : Digit Z) (l : p Z ≤ 0) (e : Rescaled Z |u|) (f : Mark u false) :
    False := by
  obtain ⟨a,ha,hf⟩ := Mark.of_abs (y:=|u|) f (abs_abs _)
  have := pass w l e ha
  unfold label at hf
  simp [side,hf] at this

theorem power {Z x v u : ℚ} (w : Digit Z) (l : p Z ≤ 0) (f : Stretch Z u)
    (wx : Atom x) (wv : Atom v) (hx : 0 < x) (eq : u^v.den = x^v.num) : False := by
  obtain ⟨r,hr⟩ : ∃ r : V, Rep u r := by
    obtain ⟨t,_,z,_,s,h⟩ := stretch w l f
    exact ⟨_,h⟩
  have tr := pass w l (.inl f) hr
  obtain ⟨a,ma,p⟩ := reduce_power hr wx hx eq
  rcases QDomain.Sieve.index_shape wv with ⟨d,w⟩|⟨d,b⟩
  · obtain ⟨k,mk,z⟩ := reduce_index ma w
    have v := table _ ma _ mk
    rw [← z,← p,d,pow_one] at v
    unfold label at v
    simp [side,v] at tr
  · have u : small (r^v.den) = true := by
      rw [p]
      rcases b with b|b
      · rw [b]; exact (fractions _ ma).1
      · rw [b]; exact (fractions _ ma).2
    rcases d with d|d|d <;> rw [d] at u <;> simp [side,u] at tr

variable {u : ℚ}
theorem Mark.sum (wx : Atom x) (wy : Atom y) : Mark (x+y) false := by
  obtain ⟨a,ma,ha⟩ := signed wx
  obtain ⟨b,mb,hb⟩ := signed wy
  obtain ⟨p,q,_⟩ := right _ ma _ mb
  rw [sub_eq_add_neg] at q
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> refine ⟨_,ha.add hb,?_⟩
  · exact p
  · exact q
  · rw [show -(a:R)+b = -((a:R)+ -b) by ring,label_neg,q]
  · rw [← neg_add,label_neg,p]

theorem Mark.mul (wx : Atom x) (wy : Atom y) : Mark (x*y) false := by
  obtain ⟨a,ma,ha⟩ := signed wx
  obtain ⟨b,mb,hb⟩ := signed wy
  have p := (right _ ma _ mb).2.2
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    exact ⟨_,ha.mul hb,by simp only [neg_mul,mul_neg,label_neg,p]⟩

theorem Mark.fact (m : ℕ) : Mark m.factorial false := by
  refine ⟨_,Rep.nat _,?_⟩
  by_cases hm : m < 132
  · exact fact_right ⟨m,hm⟩
  have d : M ∣ m.factorial := dvd_trans (show M ∣ Nat.factorial 131 by decide)
    (Nat.factorial_dvd_factorial (by omega))
  rw [(ZMod.natCast_eq_natCast_iff _ _ M).mpr (Nat.modEq_zero_iff_dvd.mpr d)]
  decide +kernel

theorem Mark.lit (h : Literal 2 u) : Mark u false := by
  rcases lit_two h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,by simpa using Rep.nat (M:=M) 44,by decide +kernel⟩
  · exact ⟨(5846279412934:ℕ),Rep.fraction 22 5 (by decide) (by decide) (by decide),by decide⟩
  · exact ⟨(6430907354223:ℕ),Rep.fraction 11 25 (by decide) (by decide) (by decide),by decide⟩
  · exact ⟨(1623966503596:ℕ),Rep.fraction 40 9 (by decide) (by decide) (by decide),by decide⟩
  · exact ⟨(1623966503592:ℕ),Rep.fraction 4 9 (by decide) (by decide) (by decide),by decide⟩



theorem no_power {Z x v u : ℚ} (w : Digit Z) (l : p Z ≤ 0) (f : Rescaled Z u) (n : 0 < u)
    (wx : Atom x) (wv : Atom v) (hx : 0 < x) (eq : u^v.den = x^v.num) : False := by
  rcases f.orient n with e|e
  · exact power w l e wx wv hx eq
  apply power w l e wx wv.neg hx
  change u⁻¹ ^ v.den = x ^ (-v.num)
  rw [inv_pow,eq,zpow_neg]

end ThreeFours.NinetyOne.Low
