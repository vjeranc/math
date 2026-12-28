import Math.ThreeFours.Growth

/-!
# The exact three-valuation image of one 4

Each seed gives a full vertical lattice ray. The horizontal coordinates
are the valuations at 199 and 59. The vertical coordinate is the valuation
at 2. Every point on a ray is attained by a positive integer.
-/
set_option autoImplicit false
namespace ThreeFours.QDomain.Rays
open Nat Cancel
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local notation "D" => numDerangements

def residue (q : ℕ) : ZMod q :=
  let u := (derMod (2*q) (2*q-1) : ZMod q)
  u*(u+1)

/-- This criterion works at any prime and has no digit hypothesis.
Two residues fix the valuation at every step of the orbit. -/
theorem progression {p d t : ℕ} [hp : Fact p.Prime] (ht : 265 ≤ t)
    (div : 2*p^(d+1) ∣ t) (lo : residue (p^d) = 0) (hi : residue (p^(d+1)) ≠ 0) (i : ℕ) :
    let n := (hop^[i]) t
    2*p^(d+1) ∣ n ∧ padicValNat p n = padicValNat p t + i*d := by
  induction i with
  | zero => simp [div]
  | succ i ih =>
    obtain ⟨u,v⟩ := ih
    have e : 2 ∣ t := dvd_trans (dvd_mul_right _ _) div
    have a := hop_iter ht e i
    have pp := hp.out.pos
    obtain ⟨c,f,_,test⟩ := multiplier a.1 a.2
    have h : ¬p^(d+1) ∣ c := by
      rw [← ZMod.natCast_eq_zero_iff,test _ (by positivity) u]
      exact hi
    have g : p^d ∣ c := by
      have l := dvd_trans (Nat.mul_dvd_mul_left 2 (pow_dvd_pow p (Nat.le_succ d))) u
      rw [← ZMod.natCast_eq_zero_iff,test _ (by positivity) l]
      exact lo
    have nc : c ≠ 0 := by rintro rfl; simp at h
    rw [padicValNat_dvd_iff_le nc] at h g
    rw [Function.iterate_succ_apply',f]
    refine ⟨dvd_mul_of_dvd_left u _,?_⟩
    rw [padicValNat.mul (by have := a.1; omega) nc,v,show padicValNat p c = d by omega,
      Nat.succ_mul,Nat.add_assoc]

set_option maxRecDepth 8192 in
/-- Two subfactorials move up exactly one lattice step. The modulus 4
distinguishes an increase of one from a general strict increase. -/
theorem step {t : ℕ} (wt : Writes 1 t) (ht : 265 ≤ t) (e : 8 ∣ t) :
    265 ≤ hop t ∧ 8 ∣ hop t ∧ (hop t).factorization 199 = t.factorization 199 ∧
      padicValNat 2 (hop t) = padicValNat 2 t + 1 := by
  obtain ⟨he,hv⟩ := progression (p:=2) (d:=1) ht e (by decide +kernel) (by decide +kernel) 1
  change 8 ∣ hop t at he
  refine ⟨(hop_step ht (by omega)).1,he,?_,hv⟩
  by_cases d : 199 ∣ t
  · have u := (progression (p:=199) (d:=0) ht (by norm_num; omega)
      (by decide +kernel) (by decide +kernel) 1).2
    rw [Nat.factorization_def _ (by norm_num : Nat.Prime 199),
      Nat.factorization_def _ (by norm_num : Nat.Prime 199)]
    exact u
  have h : ¬199 ∣ hop t := by
    intro div
    have u : D (D t)%398 = 0 := by change hop t%398 = 0; omega
    have a := wt.oneShape.natural.step199 (by omega)
    have := (UnaryPair.bounds (m:=t) (.inr rfl) (by omega)).2.2
    have b := wt.der.oneShape.natural.step199 (by omega)
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd d,Nat.factorization_eq_zero_of_not_dvd h]

theorem walk {t : ℕ} (wt : Writes 1 t) (ht : 265 ≤ t) (e : 8 ∣ t) (i : ℕ) :
    let n := (hop^[i]) t
    Writes 1 n ∧ 265 ≤ n ∧ 8 ∣ n ∧ n.factorization 199 = t.factorization 199 ∧
      padicValNat 2 n = padicValNat 2 t + i := by
  induction i with
  | zero => exact ⟨wt,ht,e,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨w,h,d,p,v⟩ := ih
    obtain ⟨g,f,a,b⟩ := step w h d
    rw [Function.iterate_succ_apply']
    exact ⟨w.der.der,g,f,a.trans p,by rw [b,v,Nat.add_assoc]⟩

/-- The nonzero horizontal coordinates are indexed by factorial seeds. -/
def OnRay (u v w : ℤ) : Prop :=
  (u = 0 ∧ v = 0 ∧ 0 ≤ w) ∨ ∃ a : ℕ, Writes 1 a ∧ 265 ≤ a ∧
    u = f199 a ∧ v = padicValNat 59 a.factorial ∧ (padicValNat 2 a.factorial : ℤ) ≤ w

theorem necessary {x : ℚ} (h : Table.Digit x) : OnRay (p x) (r x) (padicValRat 2 x) := by
  by_cases hp : 0 < p x
  · obtain ⟨a,i,wa,ha,u,rfl⟩ := HSet.normal h hp
    have v := (level h.2).unique (.high wa ha) u
    have b := (walk wa.fact (ha.trans (Nat.self_le_factorial _))
      (Nat.dvd_factorial (by decide) (by omega)) i).2.2.2.2
    exact .inr ⟨a,wa,ha,u,v,by rw [padicValRat.of_nat]; exact Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans_eq b.symm)⟩
  have g := level h.2
  have e : p x = 0 := by have := g.nonneg; omega
  have f := g.zero e
  exact .inl ⟨e,f,by have := two_large h.2; omega⟩

private theorem above {t : ℕ} (wt : Writes 1 t) (ht : 265 ≤ t) (e : 8 ∣ t)
    {w : ℤ} (hw : (padicValNat 2 t : ℤ) ≤ w) :
    ∃ n : ℕ, Writes 1 n ∧ 0 < n ∧ n.factorization 199 = t.factorization 199 ∧
      (padicValNat 2 n : ℤ) = w := by
  obtain ⟨y,h,_,a,b⟩ := walk wt ht e (w - padicValNat 2 t).toNat
  exact ⟨_,y,by omega,a,by omega⟩

private theorem three : Writes 1 (3:ℕ) := by
  have f := (show Writes 1 (4:ℕ) by norm_num; exact four).der
  rw [show D 4 = 9 by decide] at f
  have a := f.sqrt (by positivity)
  norm_num at a ⊢
  exact a

private theorem low {w : ℤ} (hw : 0 ≤ w) :
    ∃ n : ℕ, Writes 1 n ∧ 0 < n ∧ n.factorization 199 = 0 ∧ (padicValNat 2 n : ℤ) = w := by
  have two : Writes 1 (2:ℕ) := by
    have r := four.sqrt (by norm_num)
    norm_num at r ⊢
    exact r
  have four' : Writes 1 (4:ℕ) := by norm_num; exact four
  by_cases h : w < 4
  · interval_cases w
    · exact ⟨1,by simpa using one_digit_one,by decide,by decide +kernel,by decide +kernel⟩
    · exact ⟨2,two,by decide,by decide +kernel,by decide +kernel⟩
    · exact ⟨4,four',by decide,by decide +kernel,by decide +kernel⟩
    · exact ⟨24,four'.fact,by decide,by decide +kernel,by decide +kernel⟩
  have s : Writes 1 (720:ℕ) := three.fact.fact
  obtain ⟨n,y,g,p,v⟩ := above s (by decide) (by decide) (w:=w)
    (by rw [show padicValNat 2 720 = 4 by decide +kernel]; omega)
  exact ⟨n,y,g,p.trans (by decide +kernel),v⟩

theorem sufficient {u v w : ℤ} (h : OnRay u v w) :
    ∃ n : ℕ, 0 < n ∧ Table.Digit n ∧ p n = u ∧ r n = v ∧ padicValRat 2 n = w := by
  obtain ⟨n,y,g,a,b,l⟩ : ∃ n : ℕ, Writes 1 n ∧ 0 < n ∧ (n.factorization 199 : ℤ) = u ∧
      (padicValNat 2 n : ℤ) = w ∧ Level u v := by
    rcases h with ⟨rfl,rfl,hw⟩ | ⟨t,z,ht,rfl,rfl,hw⟩
    · obtain ⟨n,y,g,a,b⟩ := low hw
      exact ⟨n,y,g,by omega,b,.low⟩
    obtain ⟨n,y,g,a,b⟩ := above z.fact (ht.trans (Nat.self_le_factorial t))
      (Nat.dvd_factorial (by decide) (by omega)) hw
    exact ⟨n,y,g,by exact_mod_cast a,b,.high z ht⟩
  have hx : Table.Digit n := ⟨by positivity,by simpa [Atom] using y⟩
  have e : p n = u := by
    rw [p,padicValRat.of_nat,← Nat.factorization_def _ (by norm_num : Nat.Prime 199),a]
  exact ⟨n,g,hx,e,(level hx.2).unique l e,by rwa [padicValRat.of_nat]⟩

/-- All three coordinates of the entire nonnegative rational one-4 set. -/
theorem image (u v w : ℤ) :
    (∃ x : ℚ, Table.Digit x ∧ p x = u ∧ r x = v ∧ padicValRat 2 x = w) ↔ OnRay u v w := by
  constructor
  · rintro ⟨x,h,rfl,rfl,rfl⟩
    exact necessary h
  intro a
  obtain ⟨n,_,h,e⟩ := sufficient a
  exact ⟨n,h,e⟩

abbrev Space := ℤ × ℤ × ℤ

def point (x : ℚ) : Space := (p x, r x, padicValRat 2 x)

def region (z : Space) : Prop := OnRay z.1 z.2.1 z.2.2

private theorem realize {z : Space} (h : region z) :
    ∃ x : ℚ, 0 < x ∧ Table.Digit x ∧ point x = z := by
  obtain ⟨n,g,d,p,r,v⟩ := sufficient h
  exact ⟨n,by positivity,d,Prod.ext p (Prod.ext r v)⟩

private theorem total {ι : Type*} (s : Finset ι) (k : ι → ℤ) (x : ι → ℚ) (pos : ∀ i, 0 < x i) :
    point (∏ i ∈ s, x i ^ k i) = ∑ i ∈ s, k i • point (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [point,p,r]
  | @insert i s hi ih =>
    have u := (zpow_pos (pos i) (k i)).ne'
    have v := (Finset.prod_pos (s:=s) (fun j _ => zpow_pos (pos j) (k j))).ne'
    rw [Finset.prod_insert hi,Finset.sum_insert hi,← ih]
    ext <;> simp [point,p,r,padicValRat.mul u v]

/-- Every finite product with fixed signed integer exponents has exactly
the image obtained by adding the corresponding multiples of the rays.
An exponent is an external coefficient, with no assertion about digit cost. -/
theorem monomial {ι : Type*} [Fintype ι] (k : ι → ℤ) (z : Space) :
    (∃ x : ι → ℚ, (∀ i, 0 < x i ∧ Table.Digit (x i)) ∧ point (∏ i, x i ^ k i) = z) ↔
    (∃ y : ι → Space, (∀ i, region (y i)) ∧ ∑ i, k i • y i = z) := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨fun i => point (x i),fun i => necessary (h i).2,
      (total Finset.univ k x (fun i => (h i).1)).symm⟩
  rintro ⟨y,h,rfl⟩
  choose x pos digit eq using fun i => realize (h i)
  exact ⟨x,fun i => ⟨pos i,digit i⟩,by rw [total _ _ _ pos]; simp_rw [eq]⟩

/-- Two legal inputs of equal profile become distinguishable upon adding 1. -/
theorem addition :
    ¬ ∃ f : Space → Space → Space, ∀ x y : ℚ, 0 < x → 0 < y →
      Table.Digit x → Table.Digit y → f (point x) (point y) = point (x+y) := by
  have one : Table.Digit 1 := ⟨by norm_num,by simpa [Atom] using one_digit_one⟩
  have three' : Table.Digit 3 := ⟨by norm_num,by simpa [Atom] using three⟩
  rintro ⟨f,h⟩
  have a := h 1 1 (by norm_num) (by norm_num) one one
  have b := h 3 1 (by norm_num) (by norm_num) three' one
  rw [show point 3 = point 1 by decide +kernel,a] at b
  exact (by decide +kernel : point (1+1) ≠ point (3+1)) b

end ThreeFours.QDomain.Rays
#print axioms ThreeFours.QDomain.Rays.progression
#print axioms ThreeFours.QDomain.Rays.image
#print axioms ThreeFours.QDomain.Rays.monomial
#print axioms ThreeFours.QDomain.Rays.addition
