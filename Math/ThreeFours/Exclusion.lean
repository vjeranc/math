import Math.ThreeFours.Growth

set_option autoImplicit false

/-! ## Eliminating the two additive endings -/

/-! A nontrivial positive derangement number cannot be a fourth power.
This reduces unbounded root depths in the first row to just 0 and 1. -/
namespace ThreeFours.QDomain.Der
open Nat
local notation "D" => numDerangements

theorem two_mod_eight {m : ℕ} (hm : 8 ≤ m) (hr : m%8 = 2) :
    ¬ IsSquare (D m) := by
  let b := m - 3
  have h7 : b % 8 = 7 := by dsimp [b]; omega
  have odd : Odd b := Nat.odd_iff.mpr (by omega)
  have hj : jacobiSym (-2) b = -1 := by
    rw [jacobiSym.at_neg_two odd, ZMod.χ₈'_nat_eq_if_mod_eight, Nat.odd_iff.mp odd, h7]
    decide
  have dvd : b ∣ D m + 2 := by
    have d : b ∣ D (m-2) := by
      obtain ⟨i,hi⟩ : ∃ i, m=i+4 := ⟨m-4,by omega⟩
      rw [show m-2=i+2 by omega,numDerangements_add_two,show b=i+1 by dsimp [b]; omega]
      exact dvd_mul_right _ _
    have c : b ∣ D (m-1)+1 := by
      rw [Cancel.der_odd (by omega),show m-1-1 = m-2 by omega]
      exact dvd_mul_of_dvd_right d _
    apply (Nat.dvd_add_iff_left (dvd_refl b)).mpr
    rw [Cancel.der_even (by omega : m%2=0),
      show m*D (m-1)+1+2+b = m*(D (m-1)+1) by rw [mul_add,mul_one]; dsimp [b]; omega]
    exact dvd_mul_of_dvd_right c _
  rintro ⟨n,e⟩
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  rw [e,Nat.cast_add,Nat.cast_mul] at z
  exact ⟨(n:ZMod b),by push_cast at z ⊢; exact (eq_neg_of_add_eq_zero_left z).symm⟩

theorem even_of_square {m : ℕ} (n : D m ≠ 0) (sq : IsSquare (D m)) : m%2 = 0 := by
  have := Cancel.derParity m
  by_contra h
  exact nonsquare n (by omega) sq

theorem fourth {m : ℕ} {a : ℚ} (ha : 0 < a) (e : a^4 = (D m:ℚ)) : D m = 1 := by
  have den := congrArg Rat.den e
  rw [Rat.den_pow,Rat.den_natCast,Nat.pow_eq_one] at den
  have ae : (a.num:ℚ) = a := (Rat.den_eq_one_iff _).mp (den.resolve_right (by decide))
  have an : 0 < a.num := by exact_mod_cast ae.trans_gt ha
  have en : a.num.toNat^4 = D m := by
    have eq : (a.num:ℚ)^4 = (D m:ℚ) := ae ▸ e
    have eq' : a.num^4 = (D m:ℤ) := by exact_mod_cast eq
    obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le an.le
    rw [hi] at eq' ⊢
    exact_mod_cast eq'
  have nz : D m ≠ 0 := by
    intro h; rw [h,Nat.cast_zero] at e; exact (pow_ne_zero _ ha.ne') e
  have sq : IsSquare (D m) := ⟨a.num.toNat^2,by rw [← en]; ring⟩
  have ev := even_of_square nz sq
  have md : D m % 16 = 1 := by
    have f : ∀ i : Fin 16, i.val^4 % 16 = 0 ∨ i.val^4 % 16 = 1 := by decide
    have h := f ⟨a.num.toNat%16,by omega⟩
    change (a.num.toNat%16)^4%16 = 0 ∨ (a.num.toNat%16)^4%16 = 1 at h
    rw [← Nat.pow_mod,en] at h
    have := Cancel.derParity m
    omega
  rw [der_period 16 m (by decide) (by decide)] at md
  have table : ∀ i : Fin 16, derMod 16 i.val = 1 → i.val % 8 = 0 ∨ i.val % 8 = 2 := by decide
  have h : m%8=0 ∨ m%8=2 := by simpa using table ⟨m%16,by omega⟩ md
  by_cases lg : 8 ≤ m
  · rcases h with h|h
    · exact (der_zero_mod_eight lg h sq).elim
    · exact (two_mod_eight lg h sq).elim
  obtain rfl|rfl : m=0 ∨ m=2 := by omega
  all_goals decide

theorem depths {m s : ℕ} {B : ℚ} (hb : 0 < B) (e : B^(2^s:ℕ) = (D m:ℚ)) :
    B = D m ∨ (B^2 = (D m:ℚ) ∧ m%2=0) := by
  match s with
  | 0 => exact .inl (by simpa using e)
  | 1 =>
    have f : B^2 = (D m:ℚ) := by simpa using e
    have n : D m ≠ 0 := by
      intro h; rw [h,Nat.cast_zero] at f; exact (pow_ne_zero _ hb.ne') f
    exact .inr ⟨f,even_of_square n (Rat.isSquare_natCast_iff.mp ⟨_,by rw [← f,sq]⟩)⟩
  | s+2 =>
    have u := e
    rw [pow_add,pow_mul] at u
    have one := fourth (pow_pos hb (2^s:ℕ)) u
    left
    rw [one,Nat.cast_one] at e ⊢
    exact (pow_left_inj₀ hb.le zero_le_one (by positivity : (2^ (s+2):ℕ) ≠ 0)).mp
      (by rw [e,one_pow])

end ThreeFours.QDomain.Der

namespace ThreeFours.QDomain.DSet
open Nat Checks Depth
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
def ps := [2,13,19,31,37,43,53,61,73,79,101,109,113,127,131,193]
def c : Chart := ⟨ps,eval% edges ps,eval% targets ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem good : c.Good := by decide +kernel
abbrev M := c.M
abbrev V := ZMod M
local notation "D" => numDerangements
private def orient {q : ℕ} (m : ℕ) (x : ZMod q) : ZMod q :=
  if m%2=0 then x else -x

private theorem project {q mask : ℕ} [NeZero q] (div : q ∣ M)
    (table : ∀ i : Fin (2*q),
      Nat.testBit mask (orient i.val (derMod (2*q) i.val : ZMod q)).val = true) (m : ℕ) :
    Nat.testBit mask ((orient m (D m : V)).val % q) = true := by
  have : NeZero M := ⟨by decide⟩
  have eq : ((orient m (D m : V)).val : ZMod q) = orient m (D m : ZMod q) := by
    have e := congrArg (ZMod.castHom div (ZMod q)) (ZMod.natCast_zmod_val (orient m (D m : V)))
    rw [map_natCast] at e
    unfold orient at *
    split_ifs at * <;> simpa only [map_natCast,map_neg] using e
  have pos : 0 < 2*q := Nat.mul_pos (by decide) (NeZero.pos _)
  have mod : (D m : ZMod q) = (derMod (2*q) (m%(2*q)) : ZMod q) := by
    rw [← der_period _ _ pos (even_two_mul _)]
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr
      (Nat.mod_mod_of_dvd _ (dvd_mul_left q 2)).symm
  rw [← ZMod.val_natCast,eq,mod]
  have h := table ⟨m%(2*q),Nat.mod_lt _ pos⟩
  simp only [orient,Nat.mod_mod_of_dvd _ (dvd_mul_right 2 q)] at h ⊢
  exact h

/-- Keep the parity of the index synchronized across all prime coordinates. -/
def masks : List (ℕ × ℕ) := eval% ps.tail.map fun q =>
  (q, (List.range (2*q)).foldl (fun w i =>
    w ||| (1 <<< ((if i%2=0 then derMod (2*q) i else 2*q - derMod (2*q) i) % q))) 0)

def allowed (x : V) : Bool := masks.all fun a => a.2.testBit (x.val % a.1)

theorem image (m : ℕ) : allowed (orient m (D m : V)) = true := by
  have covers : ∀ a ∈ masks, a.1 ≠ 0 ∧ a.1 ∣ M ∧ ∀ i : Fin (2*a.1),
      a.2.testBit (orient i.val (derMod (2*a.1) i.val : ZMod a.1)).val = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨n,d,e⟩ := covers _ ha
  let : NeZero a.1 := ⟨n⟩
  exact project d e m

def rejects (x : V) : Prop :=
  allowed x = false ∧ allowed (-x) = false ∧ allowed (x*x) = false

private instance (x : V) : Decidable (rejects x) := by unfold rejects; infer_instance

theorem finite : ∀ t ∈ c.ts, ∀ z ∈ c.mag,
    rejects ((t:V)+z) ∧ rejects ((t:V)-z) := by decide +kernel

theorem excludes {L k m s : ℕ} {Z B : ℚ} (hl : 9 ≤ L) (hz : Table.Digit Z) (hb : 0 < B)
    (sg : Table.EitherSign B ((Family.N L:ℚ)^(2^k:ℕ)) Z) (e : B^(2^s:ℕ) = (D m:ℚ)) :
    False := by
  obtain ⟨z,wz,cut⟩ := sg.cut hz
  obtain ⟨x,⟨a,b,c⟩,h⟩ := translated good (test:=rejects) finite hl k wz cut
  have im := image m
  unfold orient at im
  rcases Der.depths hb e with rfl|⟨eq,ev⟩
  · rcases h with h|h
    · rw [(Rep.nat (D m)).unique h] at im
      split_ifs at im <;> simp [a,b] at im
    · rw [(Rep.nat (D m)).unique h,neg_neg] at im
      split_ifs at im <;> simp [a,b] at im
  · have u : Rep ((D m):ℚ) (x*x) := by
      rw [← eq,sq]
      rcases h with h|h
      · exact h.mul h
      · simpa only [neg_mul_neg] using h.mul h
    rw [ite_eq_left ev,(Rep.nat _).unique u,c] at im
    contradiction

end ThreeFours.QDomain.DSet

namespace ThreeFours.QDomain.RSet
open Checks Depth
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
def ps := [2,7,31,61,73,127,131]
def atlas : Chart := ⟨ps,eval% edges ps,eval% Depth.targets ps,
    eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : atlas.Good := by decide +kernel
abbrev M := atlas.M
abbrev mag := atlas.mag
abbrev V := ZMod M
abbrev ts := atlas.ts

theorem digit {x : ℚ} (h : Table.Digit x) : ∃ t ∈ mag, Rep x (t:V) := by
  simpa only [abs_of_nonneg h.1] using ok.1.digit h.2

/-- Clear the denominator using one of four possible multipliers.
The theorem `right` checks the resulting equations and exclusions. -/
def cert : List (ℕ × ℕ × ℕ) := eval% (mag.filter (fun y => y%31 != 0)).map fun y =>
  let a := Nat.gcd y (M/2)
  let g := 2 * (if a=1 then 7 else a)
  (y,g,Depth.crt ps fun p =>
    if y%p=0 then 1 else g*(((List.range p).find? fun i => y*i%p == 1).getD 0))

def gains : List ℕ := [14,122,262,854]
def bits : ℕ × ℕ × ℕ := eval% Depth.separate 112157 110749 111773
  ((Depth.points atlas).flatMap fun x => gains.map fun g => M*g + Depth.key M (g*x))
  (cert.flatMap fun (_,g,b) => mag.map fun x => M*g + Depth.key M (b*x))

def tag (x : ℕ) : Bool :=
  bits.1.testBit (x%112157) ^^ bits.2.1.testBit (x%110749) ^^ bits.2.2.testBit (x%111773)

end ThreeFours.QDomain.RSet

/-! Division without inverting a nonunit. For y*c=g, the claimed
equation implies x*c=g*B^d in the composite residue ring. -/
namespace ThreeFours.QDomain.RSet
open Nat Checks

set_option maxHeartbeats 250000000
set_option maxRecDepth 8192

def side (g : ℕ) (x : V) : Bool :=
  tag (M*g + min x.val (-x).val)

theorem side_neg (g : ℕ) (x : V) : side g (-x) = side g x := by
  rw [side,neg_neg,min_comm,side]

theorem right : ∀ a ∈ cert, a.2.1 ∈ gains ∧ (a.1:V)*a.2.2 = a.2.1 ∧
    ∀ x ∈ mag, side a.2.1 ((x:V)*a.2.2) = false := by decide +kernel

theorem cover : ∀ y ∈ mag, y%31 ≠ 0 → y ∈ cert.map Prod.fst := by decide +kernel

def Pass (b : V) : Prop := ∀ g ∈ gains, side g (b*(g:V)) = true
instance : DecidablePred Pass := fun b => by unfold Pass; infer_instance
abbrev Good := Depth.Fibre Pass

theorem flip (b : V) (h : Pass b) : Pass (-b) := by
  intro g hg
  rw [neg_mul,side_neg]
  exact h _ hg

-- Check target residues separately to bound peak kernel memory.
set_option Elab.async false
private def Check (t : ℕ) := ∀ a ∈ mag, Good ((t:V)+a) ∧ Good ((t:V)-a)
private instance (t : ℕ) : Decidable (Check t) := by unfold Check; infer_instance

private theorem c0 : Check 23338652934 := by decide +kernel
private theorem c1 : Check 20640617288 := by decide +kernel
private theorem c2 : Check 4205945228 := by decide +kernel
private theorem c3 : Check 20033473674 := by decide +kernel
private theorem c4 : Check 7608040400 := by decide +kernel
private theorem c5 : Check 21443441338 := by decide +kernel
private theorem c6 : Check 4067618578 := by decide +kernel
private theorem c7 : Check 29405216726 := by decide +kernel
private theorem c8 : Check 17340968234 := by decide +kernel
private theorem c9 : Check 24031777844 := by decide +kernel
private theorem c10 : Check 8708563726 := by decide +kernel
private theorem c11 : Check 10818244910 := by decide +kernel

theorem left : ∀ t ∈ ts, ∀ a ∈ mag, Good ((t:V)+a) ∧ Good ((t:V)-a) := by
  change ∀ t ∈ ts, Check t
  simp only [ts,atlas,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11⟩

theorem vanishes {L k s : ℕ} {Z B X Y : ℚ} (hl : 9 ≤ L) (hz : Table.Digit Z)
    (sg : Table.EitherSign B ((Family.N L:ℚ)^(2^k:ℕ)) Z)
    (hx : Table.Digit X) (hy : Table.Digit Y) (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y) :
    Rep Y (0:ZMod 31) := by
  obtain ⟨z,wz,cut⟩ := sg.cut hz
  obtain ⟨b,hb,h⟩ := Depth.rectangle ok flip left hl k s wz cut
  obtain ⟨x,mx,rx⟩ := digit hx
  obtain ⟨y,my,ry⟩ := digit hy
  by_cases zero : y%31 = 0
  · have f := ry.project (by decide : 31 ∣ M)
    rwa [(ZMod.natCast_eq_zero_iff y 31).mpr (Nat.dvd_of_mod_eq_zero zero)] at f
  obtain ⟨⟨u,g,c⟩,mc,rfl⟩ := List.mem_map.mp (cover y my zero)
  have ⟨hg,eq,ng⟩ := right _ mc
  change (u:V)*c = g at eq
  have hh : side g ((x:V)*c) = false := ng _ mx
  have aux {a : V} (ha : Rep B a) : (x:V)*c = a^(2^s:ℕ)*g := by
    have r := (ha.pow (2^s:ℕ)).mul ry
    rw [e,div_mul_cancel₀ _ ny.ne'] at r
    rw [rx.unique r,mul_assoc,eq]
  rw [aux hb,h g hg] at hh
  contradiction

end ThreeFours.QDomain.RSet

/-! No final addition or subtraction can produce a target after the
rational reduction. The bound is uniform in both root depths. -/
namespace ThreeFours.QDomain
local instance prime199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance prime59 : Fact (Nat.Prime 59) := ⟨by decide⟩

namespace Table

theorem EitherSign.pair {T Z B : ℚ} (e : EitherSign B T Z) (hz : Digit Z)
    (ht : 0 < T) (hb : 0 < B) (pt : p T = 0) (rt : 0 < r T) :
    0 ≤ p B ∧ (0 < p B → r B = 0) := by
  obtain ⟨z,w,eq⟩ := e.cut hz
  rw [abs_of_pos hb] at eq
  have nz : T+z ≠ 0 := abs_ne_zero.mp (eq ▸ hb.ne')
  have lv := level w
  unfold p r at *
  rw [eq,val_abs,val_abs]
  have low := padicValRat.min_le_padicValRat_add (p:=199) nz
  have h := lv.nonneg
  refine ⟨by omega,fun big => ?_⟩
  by_cases z0 : z = 0
  · rw [z0,add_zero,pt] at big; omega
  have sz : padicValRat 199 z = 0 := by
    by_contra v
    rw [padicValRat.add_eq_of_lt nz ht.ne' z0 (by omega)] at big
    omega
  have f := lv.zero sz
  rw [padicValRat.add_eq_min nz ht.ne' z0 (by omega)]
  omega

theorem no_ratio {L k s : ℕ} {Z B X Y : ℚ} (hl : 9 ≤ L) (hz : Digit Z) (hb : 0 < B)
    (sg : EitherSign B ((Family.N L:ℚ)^(2^k:ℕ)) Z) (hx : Digit X) (hy : Digit Y)
    (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y) : False := by
  have py := Growth.high hy ny (RSet.vanishes hl hz sg hx hy ny e)
  have nx := (div_pos_iff_of_pos_right ny).mp ((pow_pos hb (2^s:ℕ)).trans_eq e)
  have ht : 0 < (Family.N L:ℚ)^(2^k:ℕ) :=
    pow_pos (by exact_mod_cast (show 0 < Family.N L from lt_of_le_of_lt (Nat.zero_le _) (Family.grows L))) _
  have pt := (show Outer (Family.N L) ((Family.N L:ℚ)^(2^k:ℕ)) from
    ⟨k,abs_of_pos ht⟩).hit.values (family_test hl)
  have rt : 0 < r ((Family.N L:ℚ)^(2^k:ℕ)) := by
    unfold r
    rw [padicValRat.pow,padicValRat.of_nat]
    have := (family_test hl).high
    positivity
  obtain ⟨p0,p1⟩ := sg.pair hz ht hb pt.1 rt
  have a : (↑(2^s:ℕ):ℤ)*p B = p X - p Y := by
    unfold p
    rw [← padicValRat.pow,e,padicValRat.div nx.ne' ny.ne']
  have b : (↑(2^s:ℕ):ℤ)*r B = r X - r Y := by
    unfold r
    rw [← padicValRat.pow,e,padicValRat.div nx.ne' ny.ne']
  rcases p0.eq_or_lt with h|h
  · rw [← h,mul_zero] at a
    exact HSet.same hl hz hb sg hx hy ny e py (by omega)
  have u := mul_pos (by positivity : 0 < (↑(2^s:ℕ):ℤ)) h
  have := (level hy.2).strict (level hx.2) (by omega)
  rw [p1 h,mul_zero] at b
  omega

end Table
end ThreeFours.QDomain

/-! ## Entries of the rational shadow -/
namespace ThreeFours.QDomain.Growth
open Cancel
set_option maxHeartbeats 800000
variable {L s : ℕ} {T B Z X Y : ℚ}

theorem distinct_sum (t : Aim L T) (hz : Table.Digit Z) (nz : 0 < Z) (nb : 0 < B)
    (scale : Table.Scale T Z B) (hx : Table.Digit X) (hy : Table.Digit Y)
    (lt : Y < X) (ny : 0 < Y) (eq : Table.EitherSign (B^(2^s:ℕ)) X Y) : False := by
  obtain ⟨m,z⟩ := entry hz nz
  obtain ⟨a,x⟩ := entry hx (ny.trans lt)
  obtain ⟨b,y⟩ := entry hy ny
  let d : ℕ := 2^s
  have hd : 1 ≤ d := by unfold d; exact Nat.one_le_pow _ _ (by decide)
  have e : B^d=X+Y ∨ B^d=X-Y := by
    unfold Table.EitherSign at eq
    rwa [abs_of_pos (add_pos x.pos ny),abs_of_pos (sub_pos.mpr lt)] at eq
  have f := sum_bounds x y lt e
  have h := lower t hz z nb hd scale f.1
  have bpos := pow_pos nb d
  have ha := first_size t x hd h.1 (denom f.1 bpos).2.2.2 f.2.2
  have u : 4 ≤ d*V T/2 := by
    have dp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have tv := t.size.2.trans t.many
    nlinarith
  exact final_gap t x z ha hd (s:=s) rfl (cancellation x y hx hy ha lt u e bpos h) f.2 nb scale

theorem sum_order (t : Aim L T) (hz : Table.Digit Z) (nz : 0 < Z) (nb : 0 < B)
    (scale : Table.Scale T Z B) (hx : Table.Digit X) (hy : Table.Digit Y)
    (lt : Y ≤ X) (eq : Table.EitherSign (B^(2^s:ℕ)) X Y) : False := by
  have f := pow_pos nb (2^s:ℕ)
  have nx : 0 < X := by
    by_contra! h
    obtain rfl : X = 0 := by linarith [hx.1]
    obtain rfl : Y = 0 := by linarith [hy.1]
    rcases eq with e|e <;> simp at e <;> exact nb.ne' e
  rcases hy.1.eq_or_lt with h|h
  · have one : Table.Digit 1 := ⟨by norm_num,by simpa [Atom] using one_digit_one⟩
    apply no_pair t hz nz nb scale hx one nx zero_lt_one (s:=s)
    left
    rcases eq with e|e <;> simpa only [← h,add_zero,sub_zero,abs_of_pos nx,mul_one] using e
  rcases lt.eq_or_lt with rfl|l
  · have two : Table.Digit 2 := ⟨by norm_num,by have rt := four.sqrt (by norm_num); norm_num [Atom] at rt ⊢; exact rt⟩
    apply no_pair t hz nz nb scale two hy (by norm_num) h (s:=s)
    left
    rcases eq with e|e
    · rw [e,abs_of_pos (by linarith),two_mul]
    rw [sub_self,abs_zero] at e
    exact (f.ne' e).elim
  exact distinct_sum t hz nz nb scale hx hy l h eq

theorem no_sum (t : Aim L T) (hz : Table.Digit Z) (nz : 0 < Z) (nb : 0 < B)
    (scale : Table.Scale T Z B) (hx : Table.Digit X) (hy : Table.Digit Y)
    (eq : Table.EitherSign (B^(2^s:ℕ)) X Y) : False := by
  rcases le_total Y X with l|l
  · exact sum_order t hz nz nb scale hx hy l eq
  apply sum_order t hz nz nb scale hy hx l (s:=s)
  rcases eq with e|e
  · exact .inl (by rwa [add_comm])
  · exact .inr (by rwa [abs_sub_comm])

end ThreeFours.QDomain.Growth
/-! ## The rational projection misses both types of translates -/

namespace ThreeFours.QDomain.Table
open Growth
local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
variable {a b x y u T Z B : ℚ} {n s : ℕ}

private theorem digit (w : Atom x) : Digit |x| := by
  refine ⟨abs_nonneg _,?_⟩
  rcases abs_choice x with h|h
  · rwa [h]
  · rw [h]; exact w.neg

private theorem signs (x y : ℚ) : EitherSign |x+y| |x| |y| := by
  rcases abs_choice x with hx|hx <;> rcases abs_choice y with hy|hy <;> rw [hx,hy]
  · exact .inl rfl
  · exact .inr (by rw [sub_neg_eq_add])
  · exact .inr (by rw [show -x-y = -(x+y) by ring,abs_neg])
  · exact .inl (by rw [← neg_add,abs_neg])

private theorem outer_signs (x y : ℚ) : EitherSign |y| |x+y| |x| := by
  have h := signs (x+y) (-x)
  rwa [add_neg_cancel_comm,abs_neg] at h

private theorem scale (h : Join n x y) (t : Test n) :
    ∃ k : ℕ, Scale ((n:ℚ)^(2^k:ℕ)) |x| |y| := by
  obtain ⟨nx,ny⟩ := h.ne t
  rcases h with ⟨k,e⟩|⟨k,e⟩|⟨k,e⟩
  · exact ⟨k,.inl (by rw [← e,abs_mul,mul_comm])⟩
  · rw [abs_div] at e
    exact ⟨k,.inr (.inr ((div_eq_iff (abs_ne_zero.mpr ny)).mp e))⟩
  · rw [abs_div] at e
    exact ⟨k,.inr (.inl ((div_eq_iff (abs_ne_zero.mpr nx)).mp e))⟩

private theorem lift_power (b : ℚ) (h : 0 ≤ u) (pow : u^b.den = a^b.num)
    (e : |u| = |y|^(2^s:ℕ)) : Power |y| a := by
  refine ⟨b.num,(2^s:ℕ)*b.den, Nat.mul_pos (by positivity) b.den_pos,?_⟩
  rw [pow_mul,← e,abs_of_nonneg h,pow]

/-- A shadow point cannot lie on a translated or rescaled target. -/
theorem no_cut {L : ℕ} (hl : A 6 ≤ L) : ¬ Cut (Family.N L) := by
  have low : 9 ≤ L := by have := (aim hl 0).vast; omega
  have t := family_test low
  rintro ⟨x,y,wx,⟨s,u,g,e⟩,h|h⟩
  · have mark := Sieve.Mark.outer low wx h e
    have ny : y ≠ 0 := by
      intro z
      rw [z,add_zero] at h
      exact h.hit.not_level t (level wx)
    obtain ⟨k,eq⟩ := h
    have out := outer_signs x y
    rw [eq] at out
    cases g with
    | lit a => exact mark.conflict (.lit a)
    | fact m => exact mark.conflict (.fact m)
    | sum a b => exact mark.conflict (.sum a b)
    | mul a b => exact mark.conflict (.mul a b)
    | pow a b p _ eq => exact mark.power a b p eq
    | der m => exact DSet.excludes (m:=m) (s:=s) low (digit wx) (abs_pos.mpr ny) out (by rw [← e,Nat.abs_cast])
    | div wa wb nb =>
        exact no_ratio (s:=s) low (digit wx) (abs_pos.mpr ny) out (digit wa) (digit wb)
          (abs_pos.mpr nb) (by rw [← e,abs_div])
  obtain ⟨nx,ny⟩ := h.ne t
  obtain ⟨k,out⟩ := scale h t
  have d := digit wx
  have a := aim hl k
  have nu : u ≠ 0 := abs_ne_zero.mp (e.trans_ne (pow_ne_zero _ (abs_ne_zero.mpr ny)))
  have px := abs_pos.mpr nx
  have py := abs_pos.mpr ny
  cases g with
  | lit g =>
    have v : p u = 0 ∧ r u = 0 := by
      rcases lit_two g with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have vv : P (|y|^(2^s:ℕ)) = 0 ∧ R (|y|^(2^s:ℕ)) = 0 := by
      unfold p r at v
      rw [← e,P,R,p,r,val_abs,val_abs,v.1,v.2]; simp
    obtain ⟨m,z⟩ := entry d px
    obtain ⟨i,_,pz,_,f,_⟩ := measure a d px py out (by positivity : 0 < (2^s:ℕ))
      (by simp [Width,vv.1,vv.2]) z
    rw [vv.1,mul_zero] at f
    exact (mul_pos (by positivity) (P_pos.mpr pz)).ne f
  | fact m | der m =>
    have np : 0 < 2^k := by positivity
    rw [← Nat.cast_pow] at out
    rw [Nat.abs_cast] at e
    apply no_unary (t.pow_two k) (t.bits.trans (dvd_pow_self _ np.ne'))
      ((Der.family low).pow np) (by rwa [Nat.cast_pow]) d px py out (m:=m) _ e.symm
    first | exact .inl rfl | exact .inr rfl
  | sum u v => exact no_sum (s:=s) a d px py out (digit u) (digit v) (by rw [← e]; exact signs _ _)
  | pow u _ ha hu pow => exact no_power a d px py out ⟨ha.le,u⟩ ha (lift_power _ hu pow e)
  | @mul v w U V =>
    have nv := left_ne_zero_of_mul nu
    have nw := right_ne_zero_of_mul nu
    exact no_pair a d px py out (s:=s) (digit U) (digit V) (abs_pos.mpr nv)
      (abs_pos.mpr nw) (.inl (by rw [← e,abs_mul]))
  | @div v w U V nw =>
    have nv : v ≠ 0 := by rintro rfl; simp at nu
    exact no_pair a d px py out (s:=s) (digit U) (digit V) (abs_pos.mpr nv)
      (abs_pos.mpr nw) (.inr (by rw [← e,abs_div]))

end ThreeFours.QDomain.Table

namespace ThreeFours
open QDomain
variable {x y : ℝ} {a b : ℚ} {n L k : ℕ}

theorem Family.cycle109 (L k : ℕ) : Cycle109 ((N L : ZMod 109)^(2^k : ℕ)) := by
  induction k with
  | zero =>
    have h : N L % 109 = 45 := (at_test L (p := 109) (by decide)).1.trans (by decide +kernel)
    rw [pow_zero,pow_one,← ZMod.natCast_mod,h]
    left
    decide
  | succ k ih => rw [pow_succ,pow_mul]; exact ih.sq

/-- Additive translates of the target intersect the two-digit set only
at rational points. This test needs a single projection of A₂. -/
theorem A₂.translate (sc : Schanuel) (h : 0 < L)
    (hx : Writes 1 x) (hy : A₂ y) (e : x+y = (Family.N L:ℝ)^(2^k:ℕ)) : Cut (Family.N L) := by
  let T := Family.N L ^ (2^k:ℕ)
  have he : x+y = T := by simpa [T] using e
  have t := (Family.target h).pow_two k
  have pos : 0 < T := by have := t.large; unfold T; omega
  have rx : ∃ q : ℚ, (q:ℝ) = x := by
    by_contra ix
    change Irrational x at ix
    obtain ⟨j,f⟩ := hy
    have av : IsAlgebraic ℚ y := by
      rw [show y = (T:ℝ)-x by linarith]
      exact (isAlgebraic_natCast _).sub hx.one_algebraic
    rcases f.radical_or_sum sc (av.pow _) with r|⟨a,b,u,v,g⟩
    · exact ix (hx.one_radical.rational_sum (Radical.of_pow (by positivity) r)
        (r:=T) (by positivity) (by simpa using he)).1
    have hc : Cycle109 (T : ZMod 109) := by unfold T; rw [Nat.cast_pow]; exact Family.cycle109 L k
    exact no_irrational_inner_sum pos t.separated.1 hc hx.neg ix.neg u v
      (by rw [show (T:ℝ) + -x = y by linarith]; exact g)
  obtain ⟨a,rfl⟩ := rx
  obtain ⟨b,rfl⟩ : ∃ b : ℚ, (b:ℝ) = y := ⟨T-a,by push_cast; linarith⟩
  exact ⟨a,b,hx,hy.shadow sc,.inl ⟨k,by rw [show a+b=(Family.N L:ℚ)^(2^k:ℕ)
    by exact_mod_cast e,abs_of_nonneg (by positivity)]⟩⟩

theorem A₂.shift (sc : Schanuel) (h : 0 < L) (hx : Writes 1 x) (hy : A₂ y)
    (e : |x+y| = (Family.N L:ℝ)^(2^k:ℕ)) : Cut (Family.N L) := by
  rcases abs_choice (x+y) with f|f <;> rw [f] at e
  · exact translate sc h hx hy e
  rw [neg_add] at e; exact translate sc h hx.neg hy.neg e

/-- The last split is rational unless a factor cancels an irrational sum. -/
def RationalCases (n : ℕ) : Prop :=
  Cut n ∨ (∃ (k : ℕ) (x y : ℝ), Writes 1 x ∧ Irrational x ∧ AlignedSum y ∧
    Factor x y ((n:ℝ)^(2^k : ℕ)))

private theorem rational_factor (sc : Schanuel) (hx : Atom a) (hy : A₂ (b:ℝ))
    (f : Factor a b ((n:ℝ)^(2^k:ℕ))) : RationalCases n := by
  refine .inl ⟨a,b,hx,hy.shadow sc,.inr ?_⟩
  have lift {u : ℚ} (e : (n:ℝ)^(2^k:ℕ) = (u:ℝ)) : Outer n u :=
    ⟨k,by rw [show u=(n:ℚ)^(2^k:ℕ) by exact_mod_cast e.symm,abs_of_nonneg (by positivity)]⟩
  rcases f with f|f|f
  · exact .inl (lift (by rwa [Rat.cast_mul]))
  · exact .inr (.inl (lift (by rwa [Rat.cast_div])))
  · exact .inr (.inr (lift (by rwa [Rat.cast_div])))

/-- In a multiplicative translate, the rational coordinate of a mixed
product can change sides. The remaining two factors still belong to A₂. -/
theorem A₂.dilate (sc : Schanuel) (hn : n ≠ 0) (hx : Writes 1 x) (hy : A₂ y)
    (f : Factor x y ((n:ℝ)^(2^k:ℕ))) : RationalCases n := by
  obtain ⟨j,w⟩ := hy
  induction j using Nat.strong_induction_on generalizing k x y with
  | h j ih =>
    have nz : (n:ℝ)^(2^k:ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn)
    have r : ∃ q : ℚ, (q:ℝ) = (n:ℝ)^(2^k:ℕ) := ⟨(n:ℚ)^(2^k:ℕ),by simp⟩
    by_cases ix : Irrational x
    · have iy : Irrational y := fun v => ix ((f.rat_iff nz r).mpr v)
      cases j with
      | succ j =>
        rw [pow_succ',pow_mul] at w
        exact ih j (by omega) (k:=k+1) (hx.one_square ix)
          (by rw [pow_succ (2:ℕ) k,pow_mul]; exact f.sq) w
      | zero =>
        simp only [pow_zero,pow_one] at w
        have hd := (f.isolate nz).swap.dyadic hx.one_dyadic r
        have mix {a : ℝ} {b : ℚ} (ha : Writes 1 a) (hb : Atom b) (g : Factor a b y) :
            RationalCases n := by
          obtain ⟨d,u,v⟩ := f.regroup nz g
          obtain ⟨c,rfl⟩ := (v.rat_iff nz r).mpr ⟨b,rfl⟩
          exact rational_factor sc hb (A₂.factor hx ha u) v.swap
        have single (v : Writes 1 y) : RationalCases n :=
          mix v (b:=1) (by simpa [Atom] using one_digit_one) (.inl (by simp))
        rcases w.dyadic sc iy hd with ⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,g⟩
        · subst y
          by_cases na : a = 0
          · exact single (by simpa [na] using hb)
          by_cases nb : b = 0
          · exact single (by simpa [nb] using ha)
          have ra := ha.one_radical
          have rb := hb.one_radical
          have irr {u v : ℝ} (hu : Radical u) (hv : Radical v) (nu : u ≠ 0)
              (eq : a+b = u+v) : Irrational u := by
            obtain ⟨⟨p,hp⟩,_⟩ := (hu.div hd.radical).rational_sum (hv.div hd.radical)
              (r := 1) one_ne_zero (by rw [← add_div,← eq,div_self iy.ne_zero,Rat.cast_one])
            have np : p ≠ 0 := by
              intro h
              rw [h,Rat.cast_zero] at hp
              exact div_ne_zero nu iy.ne_zero hp.symm
            rw [(div_eq_iff iy.ne_zero).mp hp.symm]
            exact iy.ratCast_mul np
          exact .inr ⟨k,x,a+b,hx,ix,⟨iy,a,b,ha,hb,irr ra rb na rfl,irr rb ra nb (add_comm _ _),
            rfl,ra.ratio_of_sum rb hd.radical iy.ne_zero⟩,f⟩
        exact mix ha hb g
    obtain ⟨b,rfl⟩ := (f.rat_iff nz r).mp (not_not.mp ix)
    obtain ⟨a,rfl⟩ := not_not.mp ix
    exact rational_factor sc (a:=a) (b:=b) hx ⟨j,w⟩ f

end ThreeFours

/-! ## The rational powers of the target as an invariant -/

/-! A property preserved by sign, roots and rational exponentiation.
The exponent in this definition has no digit cost. -/
namespace ThreeFours.QDomain

def Axis (n : ℕ) (x : ℝ) : Prop :=
  ∃ (q : ℚ) (k : ℕ), 0 < k ∧ |x|^(q:ℝ) = (n:ℝ)^k

namespace Axis
open Table
variable {n L k s : ℕ} {x y : ℝ} {a b : ℚ}
local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩

theorem nonzero (h : Axis n x) (t : Test n) : x ≠ 0 ∧ Radical x := by
  obtain ⟨q,k,hk,e⟩ := h
  have ne : (n:ℝ)^k ≠ 1 := by exact_mod_cast (t.separated.pow hk).ne_one
  have nq : q ≠ 0 := by intro z; rw [z,Rat.cast_zero,Real.rpow_zero] at e; exact ne e.symm
  constructor
  · intro z
    rw [z,abs_zero,Real.zero_rpow (by exact_mod_cast nq : (q:ℝ) ≠ 0)] at e
    exact (pow_ne_zero _ (by exact_mod_cast t.separated.ne_zero : (n:ℝ) ≠ 0)) e.symm
  · apply Radical.of_abs
    apply Radical.of_rpow (abs_nonneg x) nq
    rw [e]
    simpa using Radical.rat ((n:ℚ)^k)

theorem power (h : Axis n x) {d : ℕ} (hd : 0 < d) : Axis n (x^d) := by
  obtain ⟨q,k,hk,e⟩ := h
  refine ⟨q,k*d,Nat.mul_pos hk hd,?_⟩
  rw [abs_pow,← Real.rpow_natCast_mul (abs_nonneg x),mul_comm _ (q:ℝ),
    Real.rpow_mul_natCast (abs_nonneg x),e,pow_mul]

theorem pull {q : ℚ} (p : 0 < x) (h : Axis n (x^(q:ℝ))) : Axis n x := by
  obtain ⟨r,k,hk,e⟩ := h
  refine ⟨q*r,k,hk,?_⟩
  rw [abs_of_pos (Real.rpow_pos_of_pos p _)] at e
  rw [abs_of_pos p,Rat.cast_mul,Real.rpow_mul p.le,e]

theorem rational (h : Axis n (a:ℝ)) (t : Test n) : Hit n a := by
  have na := (h.nonzero t).1
  obtain ⟨q,k,hk,e⟩ := h
  have hit : Hit n ((n:ℚ)^k) := ⟨k,by positivity,by rw [abs_of_nonneg (by positivity),zpow_natCast]⟩
  have f : ((n:ℚ)^k)^q.den = |a|^q.num := by
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_pow,Rat.cast_pow,Rat.cast_natCast,← e,clear_rpow (abs_nonneg _),
        Rat.cast_zpow,Rat.cast_abs]
  simpa only [Hit,abs_abs] using hit.base t (abs_pos.mpr (by exact_mod_cast na)) (by positivity) f

/-- A one-digit real magnitude becomes a one-digit rational magnitude
at some dyadic power. The proof stops at the first rational value. -/
theorem digit (w : Writes 1 x) (nx : x ≠ 0) :
    ∃ (j : ℕ) (X : ℚ), Digit X ∧ 0 < X ∧ (X:ℝ) = |x|^(2^j:ℕ) := by
  obtain ⟨j,r,e⟩ := w.abs.one_dyadic
  induction j generalizing x with
  | zero =>
    simp only [pow_zero,pow_one] at e
    have p : 0 < r := by exact_mod_cast (show 0 < (r:ℝ) by rw [e]; exact abs_pos.mpr nx)
    exact ⟨0,r,⟨p.le,by rw [Atom,e]; exact w.abs⟩,p,by simpa using e⟩
  | succ j ih =>
    by_cases h : Irrational x
    · rw [pow_succ',pow_mul,sq_abs] at e
      obtain ⟨m,X,hx,pos,g⟩ := ih (w.one_square h) (pow_ne_zero _ nx)
        (by rwa [abs_of_nonneg (sq_nonneg _)])
      exact ⟨m+1,X,hx,pos,by rwa [pow_succ',pow_mul,sq_abs,← abs_of_nonneg (sq_nonneg x)]⟩
    obtain ⟨u,rfl⟩ := not_not.mp h
    have p : 0 < |u| := abs_pos.mpr (by exact_mod_cast nx)
    exact ⟨0,|u|,⟨p.le,by rw [Atom,Rat.cast_abs]; exact w.abs⟩,p,by simp⟩

theorem one (t : Test n) (w : Writes 1 x) (h : Axis n x) : False := by
  obtain ⟨j,X,hx,_,e⟩ := digit w (h.nonzero t).1
  have a : Axis n (X:ℝ) := by rw [e,← abs_pow]; simpa [Axis] using h.power (by positivity : 0 < 2^j)
  exact (a.rational t).not_level t (level hx.2)

end Axis
end ThreeFours.QDomain

namespace ThreeFours.QDomain.Axis
variable {L : ℕ} {x y : ℝ} {a : ℚ}
local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩

/-- A nonzero rational share of an irrational value on the target line,
if writable with one digit, has positive valuation at 199. -/
theorem share (t : Test (Family.N L)) (h : Axis (Family.N L) y) (iy : Irrational y)
    (w : Writes 1 x) (nx : x ≠ 0) (e : x = y*(a:ℝ)) : 0 < p a := by
  obtain ⟨j,X,hx,pos,ex⟩ := digit w nx
  let d : ℕ := 2^j
  have hd : 0 < d := by unfold d; positivity
  have na : a ≠ 0 := by intro ha; apply nx; simp [e,ha]
  let Y := X/|a|^d
  have py : 0 < Y := by unfold Y; positivity
  have eq : (Y:ℝ) = |y|^d := by
    unfold Y
    rw [Rat.cast_div,Rat.cast_pow,Rat.cast_abs,ex,e,abs_mul,mul_pow]
    exact mul_div_cancel_right₀ _ (by positivity)
  have hy : Axis (Family.N L) (Y:ℝ) := by
    rw [eq,← abs_pow]; simpa [Axis] using h.power hd
  have hit := hy.rational t
  have u := (level hx.2)
  have pv := (hit.values t).1
  unfold p Y at pv
  rw [padicValRat.div pos.ne' (by positivity),padicValRat.pow,val_abs] at pv
  by_contra! hle
  have zr : r X = 0 := u.zero (by
    have := u.nonneg.1
    unfold p at *
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg d) hle
    omega)
  obtain ⟨m,_,em⟩ := hit
  rw [abs_of_pos py] at em
  have rv := congrArg (padicValRat 59) em
  unfold Y at rv
  unfold r at zr
  rw [padicValRat.div pos.ne' (by positivity),padicValRat.pow,val_abs,zr,
      padicValRat.zpow] at rv
  have cp : IsCoprime (d:ℤ) (padicValRat 59 (Family.N L)) := by
    rw [padicValRat.of_nat,← Nat.factorization_def _ (by decide : Nat.Prime 59),
        (Family.valuations L).2,show d=2^j from rfl,Nat.cast_pow]
    apply IsCoprime.pow_left
    exact ⟨-(500*(L:ℤ)),1,by push_cast; ring⟩
  obtain ⟨m',fm⟩ := cp.dvd_of_dvd_mul_right (y:=m) (by
    rw [← rv,zero_sub]; exact dvd_neg.mpr (dvd_mul_right _ _))
  have ne : (0:ℝ) < Family.N L := by exact_mod_cast (Nat.zero_le _).trans_lt (Family.grows L)
  have r : |y| = (Family.N L:ℝ)^m' := by
    apply (pow_left_inj₀ (abs_nonneg _) (by positivity) hd.ne').mp
    rw [← eq,em,fm,mul_comm (d:ℤ),zpow_mul,zpow_natCast]
    push_cast
    rfl
  have rr : ∃ u : ℚ, (u:ℝ) = |y| := ⟨(Family.N L:ℚ)^m',by simpa using r.symm⟩
  rcases abs_choice y with f|f <;> rw [f] at rr
  · exact iy rr
  exact iy.neg rr

theorem sum (t : Test (Family.N L)) (wa : Writes 1 x) (wb : Writes 1 y)
    (h : Axis (Family.N L) (x+y)) : False := by
  obtain ⟨nz,rad⟩ := h.nonzero t
  by_cases irr : Irrational (x+y)
  · by_cases na : x = 0
    · exact one t wb (by simpa [na] using h)
    by_cases nb : y = 0
    · exact one t wa (by simpa [nb] using h)
    have add : x/(x+y)+y/(x+y) = ((1:ℚ):ℝ) := by rw [← add_div,div_self nz,Rat.cast_one]
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (wa.one_radical.div rad).rational_sum
      (wb.one_radical.div rad) one_ne_zero add
    have u := share t h irr wa na (a:=a) (by rw [ha,mul_div_cancel₀ _ nz])
    have v := share t h irr wb nb (a:=b) (by rw [hb,mul_div_cancel₀ _ nz])
    rw [← ha,← hb] at add
    have eq : a+b = 1 := by exact_mod_cast add
    have bad := lt_of_lt_of_le (lt_min u v) (padicValRat.min_le_padicValRat_add
      (show a+b ≠ 0 by rw [eq]; decide))
    rw [eq,padicValRat.one] at bad
    exact lt_irrefl _ bad
  obtain ⟨q,hq⟩ := not_not.mp irr
  have nq : q ≠ 0 := by intro e; exact nz (by rw [← hq,e,Rat.cast_zero])
  obtain ⟨u,v⟩ := wa.one_radical.rational_sum wb.one_radical nq hq.symm
  obtain ⟨c,rfl⟩ := u
  obtain ⟨d,rfl⟩ := v
  have h' : Axis (Family.N L) ((c+d:ℚ):ℝ) := by rw [Rat.cast_add]; exact h
  exact (h'.rational t).sum t wa wb

end ThreeFours.QDomain.Axis

namespace ThreeFours.QDomain.Axis
open Table Growth
variable {n L : ℕ} {x y z : ℝ} {X Y : ℚ}

theorem inv (h : Axis n x) : Axis n x⁻¹ := by
  obtain ⟨q,k,hk,e⟩ := h
  exact ⟨-q,k,hk,by rw [abs_inv,Rat.cast_neg,Real.inv_rpow (abs_nonneg _),
    Real.rpow_neg (abs_nonneg _),inv_inv,e]⟩

/-- Two one-digit values and an arbitrary power. Either orientation of
the target reduces to the very same logarithmic gap estimate. -/
theorem monomial (hl : A 6 ≤ L) (hx : Digit X) (px : 0 < X)
    (hy : Digit Y) (py : 0 < Y) (j : ℤ)
    (h : Hit (Family.N L) (X*Y^j)) : False := by
  obtain ⟨k,hk,e⟩ := h.positive_or_inverse
  rw [abs_of_pos (by positivity)] at e
  have t := aim_any hl hk
  rcases e with e|e
  · exact no_power t hx px (by positivity : 0 < Y^j)
      (.inl (e.symm.trans (mul_comm _ _))) hy py ⟨j,1,by decide,pow_one _⟩
  have v : Y^(-j) = (Family.N L:ℚ)^k * X := by
    have := t.pos
    rw [zpow_neg]
    apply inv_injective
    rw [inv_inv,mul_inv,← e]
    field_simp
  exact no_power t hx px (by positivity : 0 < Y^(-j))
    (.inr (.inl v)) hy py ⟨-j,1,by decide,pow_one _⟩

theorem product (hl : A 6 ≤ L) (wx : Writes 1 x) (wy : Atom Y)
    (f : Factor x Y z) (h : Axis (Family.N L) z) : False := by
  have t := family_test (L:=L) (by have := (aim hl 0).vast; omega)
  obtain ⟨nx,ny⟩ := f.nz (h.nonzero t).1
  obtain ⟨k,X,hx,px,ex⟩ := digit wx nx
  have py : 0 < |Y| := abs_pos.mpr (by exact_mod_cast ny)
  have hy : Digit |Y| := ⟨py.le,by rw [Atom,Rat.cast_abs]; exact wy.real.abs⟩
  let d := 2^k
  have f' : Factor (X:ℝ) ((|Y|^d:ℚ):ℝ) (|z|^d) := by
    rw [Rat.cast_pow,Rat.cast_abs,ex]
    have g : Factor |x| |(Y:ℝ)| |z| := by
      rcases f with rfl|rfl|rfl
      · exact .inl (abs_mul _ _)
      · exact .inr (.inl (abs_div _ _))
      · exact .inr (.inr (abs_div _ _))
    exact g.pow _
  have g : Axis (Family.N L) (|z|^d) := by
    rw [← abs_pow]; simpa [Axis] using h.power (show 0 < d by unfold d; positivity)
  have u : ∃ m : ℤ, Axis (Family.N L) ((X*|Y|^m:ℚ):ℝ) := by
    rcases f' with a|a|a
    · exact ⟨↑(2^k:ℕ),by rw [zpow_natCast,Rat.cast_mul,← a]; exact g⟩
    · exact ⟨-↑(2^k:ℕ),by rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,Rat.cast_div,← a]; exact g⟩
    · exact ⟨-↑(2^k:ℕ),by rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,Rat.cast_div,
                                ← inv_div,← a]; exact g.inv⟩
  obtain ⟨m,hm⟩ := u
  exact monomial hl hx px hy py m (hm.rational t)

theorem point (hl : A 6 ≤ L) (w : Pair X) (h : Axis (Family.N L) (X:ℝ)) : False := by
  have t := family_test (L:=L) (by have := (aim hl 0).vast; omega)
  have v := h.rational t
  cases w with
  | lit l => exact v.literal t l
  | fact m => obtain ⟨k,hk,e⟩ := v.unary t; exact (t.not_power hk m).1 e
  | der m => obtain ⟨k,hk,e⟩ := v.unary t; exact (t.not_power hk m).2 e
  | sum a b => exact v.sum t a b
  | mul a b => exact product hl a.real b (.inl (Rat.cast_mul _ _)) h
  | div a b _ => exact product hl a.real b (.inr (.inl (Rat.cast_div _ _))) h
  | pow a b p g e => exact (v.base t p g e).not_level t (level a)

end ThreeFours.QDomain.Axis

/-! ## Algebraic powers off the target line -/
namespace ThreeFours
open QDomain

def Sector (n : ℕ) (x : ℝ) : Prop :=
  ∃ a c : ℝ, 0 ≤ a ∧ ¬ Axis n a ∧ IsAlgebraic ℚ a ∧ IsAlgebraic ℚ c ∧ |x| = a^c

variable {x y z : ℝ} {n L k : ℕ}

theorem Sector.plain (a : IsAlgebraic ℚ x) (h : ¬Axis n x) : Sector n x :=
  ⟨|x|,1,abs_nonneg _,by simpa only [Axis,abs_abs],abs_alg a,isAlgebraic_one,
    (Real.rpow_one _).symm⟩

theorem Face.sector (hl : A 6 ≤ L) (h : Face z) : Sector (Family.N L) z := by
  have t := family_test (L:=L) (by have := (Growth.aim hl 0).vast; omega)
  cases h with
  | @point z q u e =>
    have a : Radical z := Radical.of_abs (by rw [e,← Rat.cast_abs]; exact Radical.rat _)
    exact Sector.plain a.algebraic (fun w => Axis.point hl u (by simpa only [Axis,e] using w))
  | sum u v => exact Sector.plain (u.one_algebraic.add v.one_algebraic) (Axis.sum t u v)
  | scale u v f =>
    apply Sector.plain _ (Axis.product hl u v f)
    have a := u.one_radical
    have b := v.real.one_radical
    rcases f with rfl|rfl|rfl
    · exact (a.mul b).algebraic
    · exact (a.div b).algebraic
    exact (b.div a).algebraic
  | power u p _ v e =>
    exact ⟨_,_,p.le,Axis.one t u.real,u.real.one_algebraic,v.one_algebraic,e⟩

theorem A₂.sector (hl : A 6 ≤ L) (w : A₂ x) : Sector (Family.N L) x := by
  obtain ⟨j,f⟩ := w
  obtain ⟨b,c,p,h,a,g,e⟩ := f.sector hl
  let d := (2^j:ℕ)
  have dp : 0 < d := by unfold d; positivity
  have nd : (d:ℝ) ≠ 0 := by positivity
  refine ⟨b,c*(d:ℝ)⁻¹,p,h,a,g.mul (isAlgebraic_natCast _).inv,?_⟩
  apply (pow_left_inj₀ (abs_nonneg _) (Real.rpow_nonneg p _) dp.ne').mp
  rw [← Real.rpow_mul_natCast p,mul_assoc,inv_mul_cancel₀ nd,mul_one,← e,abs_pow]

theorem Sector.exponent (h : Sector n y) (sc : Schanuel) {a c : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (aa : IsAlgebraic ℚ a) (ac : IsAlgebraic ℚ c) (hp : IsAlgebraic ℚ (a^(c*y))) :
    ∃ q : ℚ, (q:ℝ) = c*y := by
  by_contra hi
  change Irrational (c*y) at hi
  have nz : c ≠ 0 := left_ne_zero_of_mul hi.ne_zero
  have tr : Transcendental ℚ |y| := by
    intro g
    have ay : IsAlgebraic ℚ y := by
      rcases abs_choice y with u|u <;> rw [u] at g
      · exact g
      simpa using g.neg
    exact sc.transcendental_rpow ha ha1 aa (ac.mul ay) hi hp
  obtain ⟨b,d,p,_,ab,ad,e⟩ := h
  rw [e] at tr
  have hb : 0 < b := p.lt_of_ne (by
    rintro rfl
    by_cases h : d=0
    · exact tr (by rw [h,Real.rpow_zero]; exact isAlgebraic_one)
    exact tr (by rw [Real.zero_rpow h]; exact isAlgebraic_zero))
  have hb1 : b ≠ 1 := by rintro rfl; exact tr (by rw [Real.one_rpow]; exact isAlgebraic_one)
  have id : Irrational d := by
    rintro ⟨q,rfl⟩
    apply tr
    apply IsAlgebraic.of_pow q.den_pos
    rw [clear_rpow p q]
    cases q.num with
    | ofNat n => simpa using ab.pow n
    | negSucc n => simpa [zpow_negSucc] using (ab.pow (n+1)).inv
  rcases abs_choice y with u|u
  · exact sc.scaled_tower ha ha1 aa hb hb1 ab ad id ac nz (by rwa [← e,u])
  exact sc.scaled_tower ha ha1 aa hb hb1 ab ad id ac.neg (neg_ne_zero.mpr nz)
    (by rwa [← e,u,neg_mul_neg])

theorem Sector.excludes (sc : Schanuel) (t : Test n) (hk : 0 < k)
    (wx : Sector n x) (wy : Sector n y) : |x|^y ≠ (n:ℝ)^k := by
  intro e
  have u := t.separated.pow hk
  obtain ⟨a,c,pa,off,aa,ac,f⟩ := wx
  rw [f,← Real.rpow_mul pa] at e
  have nz : a^(c*y) ≠ 0 := by rw [e]; exact_mod_cast u.ne_zero
  have no : a^(c*y) ≠ 1 := by rw [e]; exact_mod_cast u.ne_one
  have pos : 0 < a := by
    rcases pa.eq_or_lt with rfl|p
    · by_cases z : c*y = 0
      · exact (no (by rw [z,Real.rpow_zero])).elim
      exact (nz (Real.zero_rpow z)).elim
    exact p
  have ne : a ≠ 1 := by rintro rfl; exact no (Real.one_rpow _)
  obtain ⟨q,r⟩ := wy.exponent sc pos ne aa ac (by rw [e]; exact (isAlgebraic_natCast _).pow _)
  exact off ⟨q,k,hk,by rw [abs_of_nonneg pa,r,e]⟩

end ThreeFours

namespace ThreeFours

theorem A₂.abs {x : ℝ} (w : A₂ x) : A₂ |x| := by
  rcases abs_choice x with h|h
  · rwa [h]
  rw [h]; exact w.neg

end ThreeFours

/-! ## The separation theorem at grade three -/
namespace ThreeFours
open QDomain

/-- All operations, in both orders. The two-digit operand ranges over
the full inverse image A₂, including arbitrary factorials and derangements. -/
theorem A₂.separate (sc : Schanuel) {L k : ℕ} (hl : A 6 ≤ L)
    {x y : ℝ} (hx : Writes 1 x) (hy : A₂ y) :
    ¬ Last x y ((Family.N L:ℝ)^(2^k:ℕ)) := by
  have low : 9 ≤ L := by have := (Growth.aim hl 0).vast; omega
  have t := family_test low
  have h : 0 < L := by omega
  have sx := Sector.plain hx.one_algebraic (Axis.one t hx)
  have sy := hy.sector hl
  have eliminate : ¬ RationalCases (Family.N L) := by
    rintro (r|⟨j,a,b,u,i,v,f⟩)
    · exact Table.no_cut hl r
    obtain ⟨_,_,_,_,_,_,_,_,_,u,v,z,s,rel⟩ :=
      Cancel.to_entries ((Nat.zero_le _).trans_lt (Family.grows L)) u i v f
    exact Cancel.no_relation_from ((A_mono (by decide : 6 ≤ 6)).trans hl) (k := j) u v z s rel
  rintro (ar|e|e)
  · rcases ar with e|e|e|⟨_,e⟩|⟨_,e⟩
    · exact Table.no_cut hl (shift sc h hx hy e)
    · rw [sub_eq_add_neg] at e
      exact Table.no_cut hl (shift sc h hx hy.neg e)
    · rw [abs_mul] at e
      exact eliminate (dilate sc t.toTarget.separated.ne_zero hx.abs hy.abs (.inl e.symm))
    · rw [abs_div] at e
      exact eliminate (dilate sc t.toTarget.separated.ne_zero hx.abs hy.abs (.inr (.inl e.symm)))
    · rw [abs_div] at e
      exact eliminate (dilate sc t.toTarget.separated.ne_zero hx.abs hy.abs (.inr (.inr e.symm)))
  · exact Sector.excludes sc t (by positivity : 0 < 2^k) sx sy e
  exact Sector.excludes sc t (by positivity : 0 < 2^k) sy sx e

theorem missing_of_schanuel (sc : Schanuel) {L : ℕ} (h : A 6 ≤ L) :
    ¬Writes 3 (Family.N L) := by
  intro w
  have t := Family.target (L:=L) (by have := (Growth.aim h 0).vast; omega)
  obtain ⟨k,x,y,hx,hy,e⟩ := extract w rfl t (Nat.abs_cast _)
  exact A₂.separate sc h hx (hy.surface rfl) e

theorem infinitely_many_of_schanuel (sc : Schanuel) : InfinitelyManyMissing :=
  fun b => ⟨Family.N (A 6+b), lt_of_le_of_lt (by omega) (Family.grows _),
    missing_of_schanuel sc (by omega)⟩

theorem answer_of_schanuel (sc : Schanuel) : ¬ (∀ n : ℕ, 0 < n → Writes 3 (n:ℝ)) :=
  (infinitely_many_of_schanuel sc).not_universal

end ThreeFours
