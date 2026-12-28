import Math.ThreeFours.Residues

/-! A target-independent obstruction to the large-denominator branch.
No target orbits, translated pairs or inner square-root indices are tabulated.
The only chart in this file describes the possible residues of ONE digit. -/

namespace ThreeFours.QuotientGeometry
open QDomain QDomain.Checks QDomain.Depth Cancel
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
local instance prime199 : Fact (Nat.Prime 199) := ⟨by decide⟩
local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- A subgroup of odd index gains no new elements on taking dyadic roots. -/
theorem dyadic_subgroup {q e d : ℕ} [Fact q.Prime] (card : q-1 = e*d)
    (odd : Odd d) (x : ZMod q) (s : ℕ) :
    (x^(2^s:ℕ))^e = 1 ↔ x^e = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  refine ⟨fun h => ?_,fun h => by rw [h,one_pow]⟩
  have n : x^e ≠ 0 := by
    intro z
    rw [z,zero_pow (by positivity : (2^s:ℕ) ≠ 0)] at h
    exact zero_ne_one h
  by_cases zero : e = 0
  · simp [zero]
  have nx : x ≠ 0 := by intro z; exact n (by rw [z,zero_pow zero])
  have cyclic : (x^e)^d = 1 := by
    rw [← pow_mul,← card]; exact ZMod.pow_card_sub_one_eq_one nx
  have cop := (Nat.coprime_two_right.mpr odd).pow_right s
  simpa only [cop.gcd_eq_one,pow_one] using (pow_gcd_eq_one.mpr ⟨cyclic,h⟩)

def parts := [2,7,11,13,23]
def chart : Chart := ⟨parts,eval% edges parts,[],eval% frac parts 2 5,
    eval% frac parts 4 9,eval% frac parts 2 3⟩
private theorem closed : chart.Closed := by decide +kernel
abbrev M := chart.M
abbrev V := ZMod M
def mod2 := ZMod.castHom (by decide : 2 ∣ M) (ZMod 2)
def mod7 := ZMod.castHom (by decide : 7 ∣ M) (ZMod 7)
def mod11 := ZMod.castHom (by decide : 11 ∣ M) (ZMod 11)
def mod13 := ZMod.castHom (by decide : 13 ∣ M) (ZMod 13)
def mod23 := ZMod.castHom (by decide : 23 ∣ M) (ZMod 23)

/-- These implications are properties of a single signed digit. -/
private def OddProfile (z : V) : Prop :=
  (mod2 z = 0 → mod13 z = 1 → mod11 z = 0 ∨ mod11 z = 1 ∨ mod11 z = 2) ∧
  (mod2 z = 1 → mod11 z ≠ 0 → (mod11 z)^2 ≠ 1 → (mod13 z)^4 ≠ 1) ∧
  (mod13 z = 0 → (mod23 z)^2 ≠ 1)
private def EvenProfile (z : V) : Prop :=
  (mod2 z = 1 → mod13 z ≠ 11 ∧
    (mod13 z = 9 → mod11 z ≠ 6 ∧ mod11 z ≠ 7) ∧ (mod13 z = 5 → mod11 z ≠ 3 ∧ mod11 z ≠ 7) ∧
    (mod13 z = 3 → mod7 z ≠ 4)) ∧
  (mod2 z = 0 → ((mod11 z = 7 ∨ mod11 z = 8) → (3+mod13 z)^4 = 1 → mod7 z = 3) ∧
    ((mod11 z = 2 ∨ mod11 z = 6) → (9+mod13 z)^4 ≠ 1)) ∧
  (mod23 z = -1 → mod13 z ≠ 10 ∧ mod13 z ≠ 4)

private abbrev Profile (z : V) := OddProfile z ∧ EvenProfile z
private instance (z : V) : Decidable (Profile z) := by
  unfold Profile OddProfile EvenProfile
  infer_instance

private theorem profile {Z : ℚ} (hz : Atom Z) : ∃ z : V, Rep Z z ∧ Profile z ∧ Profile (-z) := by
  have check : ∀ i ∈ chart.mag, Profile i ∧ Profile (-(i:V)) := by decide +kernel
  obtain ⟨i,hi,h|h⟩ := closed.signed hz
  · exact ⟨_,h,check _ hi⟩
  exact ⟨_,h,(check _ hi).2,by rw [neg_neg]; exact (check _ hi).1⟩

/-- The odd target region is stable under squaring. -/
def OddTarget (n : ℕ) : Prop :=
  (n:ZMod 2) = 1 ∧ (n:ZMod 11) ≠ 0 ∧ (n:ZMod 11)^2 ≠ 1 ∧
  (n:ZMod 13) = 0 ∧ (n:ZMod 23)^2 = 1

theorem OddTarget.square {n : ℕ} (h : OddTarget n) : OddTarget (n^2) := by
  unfold OddTarget
  push_cast
  refine ⟨by rw [h.1,one_pow],pow_ne_zero _ h.2.1,?_,by rw [h.2.2.2.1]; norm_num,
    by rw [h.2.2.2.2,one_pow]⟩
  exact fun e => h.2.2.1 ((dyadic_subgroup (q:=11) (e:=2) (d:=5)
    (by decide) (by decide) _ 1).mp e)

theorem OddTarget.iterate {n : ℕ} (h : OddTarget n) (k : ℕ) : OddTarget (n^(2^k:ℕ)) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ,pow_mul]; exact ih.square

theorem target91 : OddTarget 91 := by unfold OddTarget; decide +kernel

/-- Residues incompatible with a quotient from equal or distinct seeds. -/
def Avoid (u : V) : Prop :=
  u ≠ 1 ∧ u ≠ -1 ∧ (mod2 u = 0 → mod11 u = 0 → mod7 u ≠ 0 → (mod13 u)^4 ≠ 1) ∧ (mod13 u = 0 → mod23 u ≠ 0)

instance (u : V) : Decidable (Avoid u) := by unfold Avoid; infer_instance

private theorem Avoid.neg {u : V} (h : Avoid u) : Avoid (-u) := by
  unfold Avoid
  simp only [map_neg,neg_eq_zero,neg_ne_zero,(by decide : Even 4).neg_pow]
  exact ⟨by simpa [neg_eq_iff_eq_neg] using h.2.1,by simpa using h.1,h.2.2⟩

private theorem avoidOdd {n : ℕ} (t : OddTarget n) {z : V}
    (h : OddProfile z) (g : OddProfile (-z)) : Avoid ((n:V)+z) := by
  obtain ⟨t2,t11,t11',t13,t23⟩ := t
  have unit {y w : V} (hy : OddProfile y) (wa : mod2 w = 1) (wc : mod13 w = 0)
      (wb : mod11 w ≠ 0) (wb' : (mod11 w)^2 ≠ 1) (e : w+y = 1) : False := by
    have eq (R : Type) [CommRing R] (f : V →+* R) : f y = 1 - f w := by
      rw [eq_sub_iff_add_eq,add_comm,← map_add,e,map_one]
    have ay := eq _ mod2
    have cy := eq _ mod13
    rw [wa,sub_self] at ay
    rw [wc,sub_zero] at cy
    rcases hy.1 ay cy with f|f|f
    · exact wb' (by rw [show mod11 w = 1 by linear_combination (eq _ mod11) - f,one_pow])
    · exact wb (by linear_combination (eq _ mod11) - f)
    · exact wb' (by rw [show mod11 w = -1 by linear_combination (eq _ mod11) - f]; norm_num)
  refine ⟨unit h (by rw [map_natCast,t2]) (by rw [map_natCast,t13])
    (by rwa [map_natCast]) (by rwa [map_natCast]),?_,?_,?_⟩
  · intro e
    refine unit (w:=-(n:V)) g ?_ ?_ ?_ ?_ ?_
    · rw [map_neg,map_natCast,t2]; decide
    · rw [map_neg,map_natCast,t13,neg_zero]
    · rwa [map_neg,map_natCast,neg_ne_zero]
    · rwa [map_neg,map_natCast,neg_sq]
    · rw [← neg_add,e,neg_neg]
  · simp only [map_add,map_natCast,t2,t13,zero_add]
    intro ea eb _
    have az : mod2 z = 1 := by
      rw [show mod2 z = -1 from eq_neg_of_add_eq_zero_right ea]; decide
    have bz := eq_neg_of_add_eq_zero_right eb
    exact h.2.1 az (by rwa [bz,neg_ne_zero]) (by rwa [bz,neg_sq])
  · simp only [map_add,map_natCast,t13,zero_add]
    intro ec ed
    exact h.2.2 ec (by rw [eq_neg_of_add_eq_zero_right ed,neg_sq,t23])

/-- The synchronized coordinates alternate between two sets under squaring. -/
def EvenTarget (n : ℕ) : Prop :=
  (n:ZMod 2) = 0 ∧ (n:ZMod 23) = 1 ∧
  (((n:ZMod 7) = 2 ∧ (n:ZMod 13) = 9 ∧ ((n:ZMod 11) = 5 ∨ (n:ZMod 11) = 9)) ∨
   ((n:ZMod 7) = 4 ∧ (n:ZMod 13) = 3 ∧ ((n:ZMod 11) = 3 ∨ (n:ZMod 11) = 4)))

theorem EvenTarget.square {n : ℕ} (h : EvenTarget n) : EvenTarget (n^2) := by
  unfold EvenTarget
  push_cast
  refine ⟨by rw [h.1]; norm_num, by rw [h.2.1,one_pow],?_⟩
  rcases h.2.2 with ⟨x,y,z|z⟩|⟨x,y,z|z⟩ <;> rw [x,y,z] <;> decide

theorem EvenTarget.iterate {n : ℕ} (h : EvenTarget n) (k : ℕ) : EvenTarget (n^(2^k:ℕ)) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ,pow_mul]; exact ih.square

theorem family {L : ℕ} (h : 0 < L) : EvenTarget (Family.N L) := by
  have two : 2 ∣ Family.N L := by
    obtain ⟨w,_,_,_,e⟩ := Family.multiplier L
    rw [e,Family.scale]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 h.ne') _) _
  refine ⟨(ZMod.natCast_eq_zero_iff _ _).mpr two,?_,Or.inl ⟨?_,?_,Or.inl ?_⟩⟩
  all_goals
    rw [← ZMod.natCast_mod, (Family.at_test L (by decide)).1]
    decide +kernel

private theorem avoidEven {n : ℕ} (t : EvenTarget n) {z : V}
    (h : EvenProfile z) : Avoid ((n:V)+z) := by
  obtain ⟨t2,t23,phase⟩ := t
  have pos : (n:V)+z ≠ 1 := by
    intro e
    have eq (R : Type) [CommRing R] (f : V →+* R) : f z = 1 - (n:R) := by
      rw [eq_sub_iff_add_eq,add_comm,← map_natCast f,← map_add,e,map_one]
    have odd := h.1 (by rw [eq _ mod2,t2,sub_zero])
    rcases phase with ⟨_,u,v⟩|⟨_,u,_⟩
    · have low := odd.2.2.1 (by rw [eq _ mod13,u]; decide)
      rcases v with v|v
      · exact low.2 (by rw [eq _ mod11,v]; decide)
      · exact low.1 (by rw [eq _ mod11,v]; decide)
    · exact odd.1 (by rw [eq _ mod13,u]; decide)
  have neg : (n:V)+z ≠ -1 := by
    intro e
    have eq (R : Type) [CommRing R] (f : V →+* R) : f z = -1 - (n:R) := by
      rw [eq_sub_iff_add_eq,add_comm,← map_natCast f,← map_add,e,map_neg,map_one]
    have odd := h.1 (by rw [eq _ mod2,t2]; decide)
    rcases phase with ⟨r,u,_⟩|⟨_,u,v⟩
    · exact odd.2.2.2 (by rw [eq _ mod13,u]; decide) (by rw [eq _ mod7,r]; decide)
    · have low := odd.2.1 (by rw [eq _ mod13,u]; decide)
      rcases v with v|v
      · exact low.2 (by rw [eq _ mod11,v]; decide)
      · exact low.1 (by rw [eq _ mod11,v]; decide)
  refine ⟨pos,neg,?_,?_⟩
  · simp only [map_add,map_natCast,t2,zero_add]
    intro ea eb nz
    have bz := eq_neg_of_add_eq_zero_right eb
    rcases phase with ⟨_,u,v⟩|⟨r,u,v⟩
    · rw [u]
      apply (h.2.1 ea).2
      rcases v with v|v <;> rw [bz,v] <;> decide
    · intro power
      rw [u] at power
      have ez := (h.2.1 ea).1 (by rcases v with v|v <;> rw [bz,v] <;> decide) power
      exact nz (by rw [r,ez]; decide)
  · simp only [map_add,map_natCast,t23]
    intro ec ed
    have ez := h.2.2 (eq_neg_of_add_eq_zero_right ed)
    have cz := eq_neg_of_add_eq_zero_right ec
    rcases phase with ⟨_,u,_⟩|⟨_,u,_⟩
    · exact ez.2 (by rw [cz,u]; decide)
    · exact ez.1 (by rw [cz,u]; decide)

/-- Uniform behavior of the multiplier D(D(t))/t, including the empty product. -/
private def Normal (w : ℕ) : Prop :=
  (w=1 ∨ ((w:ZMod 2)=0 ∧ (w:ZMod 11)=0)) ∧ (w:ZMod 13)^4=1 ∧ (w:ZMod 23) ≠ 0 ∧ (w:ZMod 7) ≠ 0

private theorem advance {t : ℕ} (ht : 265 ≤ t) (div : M ∣ t) :
    ∃ w : ℕ, hop t = t*w ∧ (w:ZMod 2)=0 ∧ (w:ZMod 11)=0 ∧
      (w:ZMod 13)^4=1 ∧ (w:ZMod 23) ≠ 0 ∧ (w:ZMod 7) ≠ 0 := by
  obtain ⟨w,h,e,v⟩ := Cancel.multiplier ht (dvd_trans (by decide : 2 ∣ M) div)
  refine ⟨w,h,(ZMod.natCast_eq_zero_iff w 2).mpr e,?_⟩
  have get (q : ℕ) (hq : 0 < q) (d : 2*q ∣ M) := v q hq (dvd_trans d div)
  rw [get 11 (by decide) (by decide),get 13 (by decide) (by decide),
    get 23 (by decide) (by decide),get 7 (by decide) (by decide)]
  decide +kernel

private theorem factor {t : ℕ} (ht : 265 ≤ t) (dv : M ∣ t) (k : ℕ) :
    ∃ w : ℕ, (hop^[k]) t = t*w ∧ Normal w := by
  induction k with
  | zero => exact ⟨1,by simp,by simp [Normal]⟩
  | succ k ih =>
    obtain ⟨w,e,_,i,j,k7⟩ := ih
    have big := (hop_iter ht (dvd_trans (by decide : 2 ∣ M) dv) k).1
    obtain ⟨u,f,g,h,l,r,r7⟩ := advance big (by rw [e]; exact dvd_mul_of_dvd_left dv _)
    refine ⟨w*u,?_,?_⟩
    · rw [Function.iterate_succ_apply',f,e,mul_assoc]
    · simp [Normal,Nat.cast_mul,g,h,mul_pow,i,j,l,r,k7,r7]

private theorem compare {a i j : ℕ} (ha : 265 ≤ a) (le : i ≤ j) :
    ∃ c : ℕ, (hop^[j]) a.factorial = (hop^[i]) a.factorial * c ∧ Normal c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have n : 265 ≤ a.factorial := ha.trans (Nat.self_le_factorial _)
  have dvd := dvd_trans (by decide +kernel : M ∣ (265:ℕ).factorial) (Nat.factorial_dvd_factorial ha)
  obtain ⟨c,e,_⟩ := factor n dvd i
  rw [add_comm,Function.iterate_add_apply]
  exact factor (hop_iter n (dvd_trans (by decide : 2 ∣ M) dvd) i).1
    (by rw [e]; exact dvd_mul_of_dvd_left dvd _) _

private theorem decompose {a x : ℕ} (big : 265 ≤ a) (i : ℕ) (g : a+23 ≤ x) (j : ℕ) :
    ∃ c v : ℕ, (hop^[i]) a.factorial = a.factorial * c ∧ Normal c ∧
      (hop^[j]) x.factorial = a.factorial * (M * v) := by
  have div : M ∣ a.factorial :=
    dvd_trans (by decide +kernel : M ∣ (265:ℕ).factorial) (Nat.factorial_dvd_factorial big)
  obtain ⟨c,f,u⟩ := factor (big.trans (Nat.self_le_factorial _)) div i
  have d : a.factorial*M ∣ x.factorial :=
    dvd_trans (Nat.mul_dvd_mul_left _ (by decide +kernel : M ∣ (23:ℕ).factorial))
      ((Nat.factorial_mul_factorial_dvd_factorial_add a 23).trans (Nat.factorial_dvd_factorial g))
  obtain ⟨w,e,_⟩ := factor ((show 265 ≤ x by omega).trans (Nat.self_le_factorial _))
    (dvd_trans (dvd_mul_left _ a.factorial) d) j
  obtain ⟨v,hv⟩ := d.trans (dvd_of_mul_right_eq _ e.symm)
  exact ⟨c,v,f,u,by rw [hv,mul_assoc]⟩

private theorem reject {B : ℚ} {s : ℕ} {u : V} {w : ℕ} (hu : Avoid u)
    (hb : Rep B u) (pos : 0 < B) (nw : Normal w)
    (eq : B^(2^s:ℕ) = w ∨ B^(2^s:ℕ)*w = 1) : False := by
  obtain ⟨one|⟨even,zero⟩,power,_,unit7⟩ := nw
  · have h : B^(2^s:ℕ) = 1 := by simpa [one] using eq
    have e : B = 1 := (pow_left_inj₀ pos.le zero_le_one (by positivity : (2^s:ℕ) ≠ 0)).mp
      (h.trans (one_pow _).symm)
    rw [e] at hb
    exact hu.1 (hb.unique (by simpa using (Rep.nat (M:=M) 1)))
  have rv := hb.pow (2^s:ℕ)
  rcases eq with e|e
  · rw [e] at rv
    have f := rv.unique (Rep.nat _)
    have ea := congrArg mod2 f
    have eb := congrArg mod11 f
    have ec := congrArg mod13 f
    rw [map_pow,map_natCast,even] at ea
    rw [map_pow,map_natCast,zero] at eb
    rw [map_pow,map_natCast] at ec
    have se := congrArg mod7 f
    rw [map_pow,map_natCast] at se
    have sn : mod7 u ≠ 0 := by
      intro ez
      rw [ez,zero_pow (by positivity : (2^s:ℕ) ≠ 0)] at se
      exact unit7 se.symm
    apply hu.2.2.1 (eq_zero_of_pow_eq_zero ea) (eq_zero_of_pow_eq_zero eb) sn
    apply (dyadic_subgroup (q:=13) (e:=4) (d:=3) (by decide) (by decide) _ s).mp
    rwa [ec]
  · have p := rv.mul (Rep.nat w)
    rw [e] at p
    have f := congrArg mod11 (p.unique (by simpa using (Rep.nat (M:=M) 1) : Rep 1 (1:V)))
    rw [map_mul,map_natCast,zero,mul_zero,map_one] at f
    exact zero_ne_one f

/-- The translated targets avoid all three possible quotient patterns. -/
theorem avoids {n : ℕ} {Z B : ℚ} (t : OddTarget n ∨ EvenTarget n) (hz : Atom Z)
    (sg : |B| = |(n:ℚ) + Z|) : ∃ u : V, Rep B u ∧ Avoid u := by
  obtain ⟨z,rep,h,g⟩ := profile hz
  have ht : Avoid ((n:V)+z) := t.elim (fun t => avoidOdd t h.1 g.1) (fun t => avoidEven t h.2)
  have hr := (Rep.nat n).add rep
  rcases abs_eq_abs.mp sg with f|f
  · exact ⟨_,f.symm ▸ hr,ht⟩
  exact ⟨_,f.symm ▸ hr.neg,ht.neg⟩

/-- All integers in either region, at arbitrary inner depth. -/
theorem excludes {n s : ℕ} {Z B X Y : ℚ} (t : OddTarget n ∨ EvenTarget n) (hz : Atom Z) (hb : 0 < B)
    (sg : |B| = |(n:ℚ) + Z|) (hx : Table.Digit X) (hy : Table.Digit Y)
    (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y) (py : 0 < p Y) : False := by
  obtain ⟨u,hu,hv⟩ := avoids t hz sg
  have rv := hu.pow (2^s:ℕ)
  have nx := (div_pos_iff_of_pos_right ny).mp ((pow_pos hb (2^s:ℕ)).trans_eq e)
  have hb0 : 0 ≤ p B := by
    have nb := abs_ne_zero.mpr hb.ne'
    rw [sg] at nb
    have hn := abs_ne_zero.mp nb
    have lo := (level hz).nonneg
    unfold p at *
    rw [← val_abs _ B,sg,val_abs]
    have v := padicValRat.min_le_padicValRat_add (p:=199) hn
    rw [padicValRat.of_nat] at v
    omega
  have nxy : p Y ≤ p X := by
    have eq : (↑(2^s:ℕ):ℤ)*p B = p X - p Y := by
      unfold p
      rw [← padicValRat.pow,e,padicValRat.div nx.ne' ny.ne']
    have := mul_nonneg (Int.natCast_nonneg (2^s:ℕ)) hb0
    omega
  obtain ⟨x,i,wx,hx0,xp,ex⟩ := HSet.normal hx (py.trans_le nxy)
  obtain ⟨a,j,wa,ha,yp,ey⟩ := HSet.normal hy py
  rcases lt_trichotomy x a with l|l|l
  · have := seed_gap wx wa hx0 l; omega
  · subst x
    rcases le_total j i with u|u
    · obtain ⟨c,f,g⟩ := compare ha u
      have F : X = Y*c := by rw [ex,ey,f,Nat.cast_mul]
      exact reject hv hu hb g (.inl (by rw [e,F,mul_div_cancel_left₀ _ ny.ne']))
    · obtain ⟨c,f,g⟩ := compare ha u
      have F : Y = X*c := by rw [ex,ey,f,Nat.cast_mul]
      exact reject hv hu hb g (.inr (by rw [e,div_mul_eq_mul_div,← F,div_self ny.ne']))
  have gap := digit_gap wx wa hx0 l
  obtain ⟨w,v,f,g,h⟩ := decompose ha j (x:=x) (by omega) i
  have id : B^(2^s:ℕ) * w = (↑(M*v:ℕ):ℚ) := by
    apply mul_left_cancel₀ (show (a.factorial:ℚ) ≠ 0 by positivity)
    rw [mul_left_comm,← Nat.cast_mul,← f,← ey,e,div_mul_cancel₀ _ ny.ne',
      ex,h,Nat.cast_mul a.factorial]
  have z := rv.mul (Rep.nat w)
  rw [id] at z
  have eq := z.unique (Rep.nat _)
  rw [Nat.cast_mul,ZMod.natCast_self,zero_mul] at eq

  apply hv.2.2.2
  · have h13 := congrArg mod13 eq
    rw [map_mul,map_pow,map_natCast,map_zero] at h13
    have nz : (↑w : ZMod 13) ≠ 0 := by
      intro f
      have h := g.2.1
      rw [f] at h
      norm_num at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h13).resolve_right nz)
  · have h23 := congrArg mod23 eq
    rw [map_mul,map_pow,map_natCast,map_zero] at h23
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h23).resolve_right g.2.2.1)

/-- The original large-denominator statement now follows without enumerating
the orbit of 91 or the inner square-root indices. -/
theorem excludes91 {k s : ℕ} {Z B X Y : ℚ} (hz : Atom Z) (hb : 0 < B)
    (sg : |B| = |(91:ℚ)^(2^k:ℕ) + Z|) (hx : Table.Digit X) (hy : Table.Digit Y)
    (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y) (py : 0 < p Y) : False := by
  apply excludes (Or.inl (target91.iterate k)) hz hb _ hx hy ny e py
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using sg

theorem excludesFamily {L k s : ℕ} (h : 0 < L) {Z B X Y : ℚ} (hz : Atom Z) (hb : 0 < B)
    (sg : |B| = |(Family.N L:ℚ)^(2^k:ℕ) + Z|) (hx : Table.Digit X) (hy : Table.Digit Y)
    (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y) (py : 0 < p Y) : False := by
  apply excludes (Or.inr ((family h).iterate k)) hz hb _ hx hy ny e py
  simpa only [Nat.cast_pow] using sg

end ThreeFours.QuotientGeometry
