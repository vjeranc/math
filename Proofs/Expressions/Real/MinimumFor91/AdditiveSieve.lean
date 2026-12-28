import Proofs.Expressions.Real.MinimumFor91.Residues

namespace ThreeFours.NinetyOne.Simple
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
open Residues
open QDomain.Sieve (reps exp_residue exps)
def ps : List ℕ := [8, 7, 11, 13, 31, 41, 73, 61]
def atlas : Chart := ⟨ps,eval% edges ps,eval% targets91 ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : Valid atlas := by decide +kernel
abbrev M := atlas.M
abbrev V := ZMod M
abbrev mag := atlas.mag
abbrev ts := atlas.ts

def inverses : List Nat := eval% (mag.filter (fun y => y.gcd M == 1)).map fun y =>
  Depth.frac ps 1 y

def bases := mag ++ inverses
def bits : ℕ × ℕ × ℕ := eval% Depth.separate 27943 27239 29803 (Depth.points atlas)
  (((mag.flatMap fun a => mag.flatMap fun b => [a+b, a+M-b, a*b]) ++
    ((List.range 74).map Nat.factorial) ++
    [44,18129352846,29006964547,20143725384,20143725380] ++
    (bases.flatMap fun x => reps.map fun n => ((x : ZMod M)^n).val)).map (Depth.key M))

def tag (x : ℕ) : Bool :=
  bits.1.testBit (x%27943) ^^ bits.2.1.testBit (x%27239) ^^ bits.2.2.testBit (x%29803)

def smallMask (p : ℕ) : ℕ :=
  (bases.flatMap fun a => [a^2,a^4]).foldl (fun m x => m ||| (1 <<< (Depth.key M x % p))) 0

def smallTag (n : ℕ) : Bool :=
  (eval% smallMask 8137).testBit (n%8137) && (eval% smallMask 8191).testBit (n%8191) &&
  (eval% smallMask 8209).testBit (n%8209) && (eval% smallMask 8231).testBit (n%8231) &&
  (eval% smallMask 8233).testBit (n%8233)

abbrev R := ZMod M

def small (x : R) : Bool := smallTag (min x.val (-x).val)

def side (x : R) : Bool :=
  tag (min x.val (-x).val) && !small (x^3) && !small (x^5) && !small (x^9)

@[simp] theorem side_neg (x : R) : side (-x) = side x := by
  have f (m : ℕ) (hm : Odd m) : small ((-x)^m) = small (x^m) := by
    rw [hm.neg_pow]; simp only [small,neg_neg,min_comm]
  rw [side,neg_neg,min_comm (-x).val,f 3 (by decide),f 5 (by decide),f 9 (by decide)]
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 200000000

theorem right : ∀ a ∈ mag, ∀ b ∈ mag,
    side ((a:R)+b) = false ∧ side ((a:R)-b) = false ∧ side ((a:R)*b) = false := by
  decide +kernel

theorem units : ∀ a ∈ mag, Nat.Coprime a M → ∃ d ∈ inverses, (a:R)*d = 1 := by
  decide +kernel

theorem fact_right : ∀ a : Fin 74, side ((a.val.factorial : ℕ):R) = false := by
  decide +kernel

def Pass (x : R) : Prop := side x = true
instance : DecidablePred Pass := fun x => by unfold Pass; infer_instance

-- Check one target residue per kernel call so the reductions for all
-- fourteen rows do not have to be kept in memory at the same time.
private abbrev TargetRow (t : ℕ) : Prop :=
  ∀ z ∈ atlas.mag, Fibre Pass ((t:R)+z) ∧ Fibre Pass ((t:R)-z)

theorem left : ∀ t ∈ atlas.ts, ∀ z ∈ atlas.mag,
    Fibre Pass ((t:R)+z) ∧ Fibre Pass ((t:R)-z) := by
  change ∀ t ∈ atlas.ts, TargetRow t
  simp only [atlas, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

variable {x y : ℚ}
theorem unsigned (w : Atom x) : ∃ t ∈ mag, Rep |x| (t:R) := ok.1.digit w

theorem digit (w : Atom x) : ∃ t ∈ mag, Rep x (t:R) ∨ Rep x (- (t:R)) := by
  obtain ⟨t,tm,h⟩ := unsigned w
  refine ⟨t,tm,?_⟩
  rcases abs_choice x with e|e
  · exact Or.inl (e ▸ h)
  · right; simpa only [e,neg_neg] using h.neg

def Mark (x : ℚ) (c : Bool) : Prop := ∃ a : R, Rep x a ∧ side a = c

theorem Mark.conflict (h : Mark x true) (g : Mark x false) : False := by
  obtain ⟨_,u,c⟩ := h
  obtain ⟨_,v,d⟩ := g
  rw [u.unique v,d] at c
  contradiction

theorem Mark.of_abs {c : Bool} (h : Mark x c) (e : |y| = |x|) : Mark y c := by
  rcases abs_eq_abs.mp e with rfl|rfl
  · exact h
  obtain ⟨a,u,v⟩ := h
  exact ⟨-a,u.neg,by rw [side_neg,v]⟩

theorem Mark.outer {s : ℕ} {u : ℚ} (w : Atom x)
    (g : Outer 91 (x+y)) (e : |u| = |y|^(2^s : ℕ)) : Mark u true := by
  obtain ⟨k,h⟩ := g
  obtain ⟨z,wz,hz⟩ := translate_eq w h
  obtain ⟨b,hb,hp⟩ := square_grid ok (test := Pass)
    (by intro a; unfold Pass; rw [side_neg]; exact id) left k s wz hz
  exact Mark.of_abs (x := y^(2^s:ℕ)) ⟨_,hb.pow _,hp⟩ (by rw [e,abs_pow])

private theorem period : ∀ a ∈ bases, a^2525%M = a^5%M := by decide +kernel

theorem reduce_index {a n : ℕ} (ha : a ∈ bases) (w : Writes 1 n) :
    ∃ k ∈ reps, (a : ZMod M)^n = (a : ZMod M)^k := by
  by_cases hn : n < 5
  · exact ⟨n,by interval_cases n <;> decide,rfl⟩
  have p : (a : ZMod M)^2525 = (a : ZMod M)^5 := by
    rw [← Nat.cast_pow,← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr (period a ha)
  have loop (m : ℕ) (hm : 5 ≤ m) (t : ℕ) :
      (a : ZMod M)^(m + 2520*t) = (a : ZMod M)^m := by
    induction t with
    | zero => simp
    | succ i ih =>
      rw [show m + 2520*(i+1) = m + 2520*i - 5 + 2525 by omega, pow_add, p,
        ← pow_add,Nat.sub_add_cancel (by omega)]
      exact ih
  have mem : ∀ b ∈ exps, 2520+b ∈ reps := by decide +kernel
  refine ⟨2520+n%2520,mem _ (exp_residue w),?_⟩
  have h := loop n (by omega) 1
  have r := loop (2520+n%2520) (by omega) (n/2520)
  rw [show 2520+n%2520+2520*(n/2520) = n+2520*1 by omega,h] at r
  exact r

private theorem table : ∀ a ∈ bases, ∀ n ∈ reps, side ((↑(a^n:ℕ)):R) = false := by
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

theorem Mark.power {x v u : ℚ} (h : Mark u true) (wx : Atom x) (wv : Atom v)
    (hx : 0 < x) (eq : u^v.den = x^v.num) : False := by
  obtain ⟨r,hr,tr⟩ := h
  obtain ⟨a,ma,p⟩ := reduce_power hr wx hx eq
  rcases QDomain.Sieve.index_shape wv with ⟨d,w⟩|⟨d,b⟩
  · obtain ⟨k,mk,z⟩ := reduce_index ma w
    have v := table _ ma _ mk
    rw [Nat.cast_pow,← z,← p,d,pow_one,tr] at v
    contradiction
  · have u : small (r^v.den) = true := by
      rw [p]
      rcases b with b|b
      · rw [b]; exact (fractions _ ma).1
      · rw [b]; exact (fractions _ ma).2
    rcases d with d|d|d <;> rw [d] at u <;> simp [side,u] at tr

variable {u : ℚ}
theorem Mark.sum (wx : Atom x) (wy : Atom y) : Mark (x+y) false := by
  obtain ⟨a,ma,ha⟩ := digit wx
  obtain ⟨b,mb,hb⟩ := digit wy
  obtain ⟨p,q,_⟩ := right _ ma _ mb
  rw [sub_eq_add_neg] at q
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> refine ⟨_,ha.add hb,?_⟩
  · exact p
  · exact q
  · rw [show -(a:R)+b = -((a:R)+ -b) by ring,side_neg,q]
  · rw [← neg_add,side_neg,p]

theorem Mark.mul (wx : Atom x) (wy : Atom y) : Mark (x*y) false := by
  obtain ⟨a,ma,ha⟩ := digit wx
  obtain ⟨b,mb,hb⟩ := digit wy
  have p := (right _ ma _ mb).2.2
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    exact ⟨_,ha.mul hb,by simp only [neg_mul,mul_neg,side_neg,p]⟩

theorem Mark.fact (m : ℕ) : Mark m.factorial false := by
  refine ⟨_,Rep.nat _,?_⟩
  by_cases hm : m < 74
  · exact fact_right ⟨m,hm⟩
  have d : M ∣ m.factorial := dvd_trans (show M ∣ Nat.factorial 73 by decide)
    (Nat.factorial_dvd_factorial (by omega))
  rw [(ZMod.natCast_eq_natCast_iff _ _ M).mpr (Nat.modEq_zero_iff_dvd.mpr d)]
  decide +kernel

theorem Mark.lit (h : Literal 2 u) : Mark u false := by
  rcases lit_two h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,by simpa using Rep.nat (M:=M) 44,by decide +kernel⟩
  · exact ⟨(18129352846:ℕ),Rep.fraction 22 5 (by decide) (by decide) (by decide),by decide⟩
  · exact ⟨(29006964547:ℕ),Rep.fraction 11 25 (by decide) (by decide) (by decide),by decide⟩
  · exact ⟨(20143725384:ℕ),Rep.fraction 40 9 (by decide) (by decide) (by decide),by decide⟩
  · exact ⟨(20143725380:ℕ),Rep.fraction 4 9 (by decide) (by decide) (by decide),by decide⟩


end ThreeFours.NinetyOne.Simple
