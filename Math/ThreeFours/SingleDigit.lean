import Math.ThreeFours.Growth

/-! Valuations along iterates of two derangements, starting at a factorial. -/

namespace ThreeFours.SingleDigit
open Nat QDomain Cancel
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
local notation "D" => numDerangements
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩

abbrev path (a i : ℕ) := (hop^[i]) a.factorial
def G (X : ℚ) := padicValRat 2 X - padicValRat 11 X
def g (a : ℕ) := G a.factorial
def v (n a : ℕ) := padicValRat n a.factorial
def Wrote (a : ℕ) : Prop := Writes 1 a ∧ 265 ≤ a

structure Ray (X : ℚ) (a i : ℕ) : Prop where
  base : Wrote a
  eq : X = path a i

variable {a b i j k : ℕ} {X Y Z : ℚ}

theorem ray (w : 0 < X ∧ Atom X) (h : 0 < p X) : ∃ a i, Ray X a i := by
  obtain ⟨a,i,u,l,_,r⟩ := HSet.normal ⟨w.1.le,w.2⟩ h
  exact ⟨a,i,⟨⟨u,l⟩,r⟩⟩

theorem path_dvd (ha : 265 ≤ a) (i : ℕ) : a.factorial ∣ path a i := by
  induction i with
  | zero => exact dvd_refl _
  | succ i ih =>
    obtain ⟨m,e⟩ := hop_iter (ha.trans (Nat.self_le_factorial a)) (Nat.dvd_factorial (by decide : 0 < 2)
      (by omega)) i
    obtain ⟨c,f,_⟩ := multiplier m e
    unfold path at *
    rw [Function.iterate_succ_apply',f]
    exact dvd_mul_of_dvd_left ih _

theorem path_big (ha : 265 ≤ a) (i : ℕ) : 265 ≤ path a i ∧ 2 ∣ path a i :=
  hop_iter (ha.trans (Nat.self_le_factorial a)) (Nat.dvd_factorial (by decide : 0 < 2) (by omega)) i

theorem path_le (ha : 265 ≤ a) (i : ℕ) : a.factorial ≤ path a i :=
  Nat.le_of_dvd (by have := (path_big ha i).1; omega) (path_dvd ha i)

theorem path_inc (ha : 265 ≤ a) : StrictMono (path a) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have t := (path_big ha i).1
  have g := (UnaryPair.bounds (m:=path a i) (.inr rfl) (by omega)).2.2
  have d := (UnaryPair.bounds (m:=D (path a i)) (.inr rfl) (by omega)).2.2
  rw [show path a (i+1) = hop (path a i) from Function.iterate_succ_apply' ..]
  exact g.trans d

theorem path_write (ha : Wrote a) (i : ℕ) : Writes 1 (path a i) := by
  induction i with
  | zero => exact .fact ha.1
  | succ i ih =>
    rw [show path a (i+1) = hop (path a i) from Function.iterate_succ_apply' ..]
    exact .der (.der ih)

theorem val_one {p c : ℕ} [Fact p.Prime] (hp : 1 < p) (e : c % (p*p) = p) :
    padicValNat p c = 1 := by
  have nz : c ≠ 0 := by intro h; rw [h,zero_mod] at e; omega
  have d : p ∣ c := (Nat.dvd_mod_iff (dvd_mul_right _ _)).mp (by rw [e])
  have no : ¬p^2 ∣ c := by rw [sq,Nat.dvd_iff_mod_eq_zero,e]; omega
  rw [padicValNat_dvd_iff_le nz] at no
  have := (dvd_iff_padicValNat_ne_zero nz).mp d
  omega

theorem advance (ha : 265 ≤ a) (i : ℕ) :
    ∃ c : ℕ, path a (i+1) = path a i*c ∧ 0 < c ∧
      padicValNat 2 c = 1 ∧ padicValNat 11 c = 1 ∧
      padicValNat 7 c = 0 ∧ padicValNat 13 c = 0 ∧ padicValNat 199 c = 0 := by
  obtain ⟨ht,ev⟩ := path_big ha i
  obtain ⟨c,f,_,l⟩ := multiplier ht ev
  have e : path a (i+1) = path a i*c := (Function.iterate_succ_apply' ..).trans f
  have h (u : ℕ) (hu : 0 < u) (d : 2*u ∣ (265:ℕ).factorial) :=
    l u hu (d.trans ((Nat.factorial_dvd_factorial ha).trans (path_dvd ha i)))
  have two : c % 4 = 2 := by
    rw [← ZMod.val_natCast,h 4 (by decide) (by decide +kernel)]
    decide +kernel
  have eleven : c % 121 = 11 := by
    rw [← ZMod.val_natCast,h 121 (by decide) (by decide +kernel)]
    decide +kernel
  refine ⟨c,e,by omega,val_one (by decide) two,val_one (by decide) eleven,?_,?_,?_⟩
  all_goals
    apply padicValNat.eq_zero_of_not_dvd
    rw [← ZMod.natCast_eq_zero_iff,h _ (by decide) (by decide +kernel)]
    decide +kernel

theorem path_val (ha : 265 ≤ a) (i : ℕ) :
    padicValRat 2 (path a i) = v 2 a + i ∧ padicValRat 11 (path a i) = v 11 a + i ∧
    padicValRat 7 (path a i) = v 7 a ∧ padicValRat 13 (path a i) = v 13 a ∧
    p (path a i) = f199 a := by
  induction i with
  | zero =>
    simp only [path,Function.iterate_zero_apply,v,Nat.cast_zero,add_zero,p,f199,
      Nat.factorization_def _ (by decide : Nat.Prime 199),padicValRat.of_nat,and_self]
  | succ i ih =>
    obtain ⟨c,f,h,a1,a2,a3,a4,a5⟩ := advance ha i
    have pos : (path a i:ℚ) ≠ 0 := by exact_mod_cast (show path a i ≠ 0 by have := (path_big ha i).1; omega)
    have nz : (c:ℚ) ≠ 0 := by positivity
    unfold p at *
    rw [f,Nat.cast_mul]
    simp only [padicValRat.mul pos nz,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,ih.2.2.2.2]
    simp only [padicValRat.of_nat,a1,a2,a3,a4,a5]
    omega

theorem Ray.values (h : Ray X a i) :
    p X = f199 a ∧ G X = g a ∧ padicValRat 7 X = v 7 a ∧ padicValRat 13 X = v 13 a ∧
    padicValRat 2 X = v 2 a + i ∧ padicValRat 11 X = v 11 a + i := by
  rw [h.eq]
  obtain ⟨l,m,r,s,t⟩ := path_val h.base.2 i
  exact ⟨t,by rw [G,l,m,add_sub_add_right_eq_sub]; rfl,r,s,l,m⟩

theorem v_bounds (p a : ℕ) (hp : p.Prime) :
    (↑(a/p:ℕ):ℤ) ≤ v p a ∧ v p a ≤ (↑(a/(p-1):ℕ):ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  have f := Nat.factorization_factorial_le_div_pred hp a
  rw [Nat.factorization_def _ hp] at f
  unfold v
  rw [padicValRat.of_nat]
  refine ⟨?_,by omega⟩
  rw [← padicValNat_mul_div_factorial a,padicValNat_factorial_mul]
  omega

theorem v_mono (wa : Wrote a) (wb : Wrote b) (h : a < b) : v 7 a < v 7 b := by
  have g := digit_gap wb.1 wa.1 wb.2 h
  have := v_bounds 7 a (by decide)
  have := v_bounds 7 b (by decide)
  have := wa.2
  omega

theorem g_mono (wa : Wrote a) (wb : Wrote b) (h : a < b) : g a < g b := by
  have u := digit_gap wb.1 wa.1 wb.2 h
  have ha := wa.2
  have x := v_bounds 2 a (by decide)
  have y := v_bounds 2 b (by decide)
  have m := v_bounds 11 a (by decide)
  have n := v_bounds 11 b (by decide)
  change v 2 a - v 11 a < v 2 b - v 11 b
  omega

theorem eq_of_P (x : Ray X a i) (y : Ray Y b j) (eq : p X = p Y) : a=b := by
  rw [x.values.1,y.values.1] at eq
  rcases lt_trichotomy a b with l|l|l
  · have := seed_gap x.base.1 y.base.1 x.base.2 l; omega
  · exact l
  have := seed_gap y.base.1 x.base.1 y.base.2 l; omega

theorem eq_of_G (x : Ray X a i) (y : Ray Y b j) (eq : G X = G Y) : a=b := by
  rw [x.values.2.1,y.values.2.1] at eq
  rcases lt_trichotomy a b with l|l|l
  · exact ((g_mono x.base y.base l).ne eq).elim
  · exact l
  exact ((g_mono y.base x.base l).ne eq.symm).elim

theorem Gtie (x : Ray X a i) (y : Ray Y b j) (eq : G X = G Y)
    (e : padicValRat 2 X = padicValRat 2 Y) : X=Y := by
  obtain rfl := eq_of_G x y eq
  rw [x.values.2.2.2.2.1,y.values.2.2.2.2.1] at e
  rw [x.eq,y.eq,show i=j by omega]

theorem credit (x : Wrote a) : a ≤ 265*f199 a ∧ 198*f199 a ≤ a := by
  have t := f199_bounds a
  by_cases h : 800 ≤ a
  · omega
  obtain ⟨n,w,g⟩ := x.1.origin x.2
  have b := g.input x.2
  have z := (g.bounds b).1
  have l : n < 7 := by
    by_contra! h
    have := Nat.factorial_le h
    rw [show factorial 7=5040 by decide] at this
    omega
  obtain rfl : n=6 := by omega
  rcases g with rfl|rfl <;> norm_num [show D 6=265 by decide,show factorial 6=720 by decide] at t ⊢ <;> omega

theorem signs (x y : ℚ) : |x+y| = |x|+|y| ∨ |x+y| = abs (|x|-|y|) := by
  rcases abs_choice x with hx|hx <;> rcases abs_choice y with hy|hy <;> rw [hx,hy]
  · have := abs_nonneg x; have := abs_nonneg y
    left; exact abs_of_nonneg (by linarith)
  · exact .inr (by rw [sub_neg_eq_add])
  · exact .inr (by rw [show -x-y = -(x+y) by ring,abs_neg])
  · have := abs_nonneg x; have := abs_nonneg y
    left; rw [← neg_add]; exact abs_of_nonpos (by linarith)

theorem magnitude_digit {x : ℚ} (w : Atom x) : Table.Digit |x| := by
  refine ⟨abs_nonneg _,?_⟩
  rcases abs_choice x with h|h
  · rwa [h]
  · rw [h]; exact w.neg

end ThreeFours.SingleDigit
