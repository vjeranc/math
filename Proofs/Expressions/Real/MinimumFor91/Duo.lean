import Proofs.Expressions.Real.MinimumFor91.TwoTerms

namespace ThreeFours.NinetyOne.Geo
open Nat hiding log
open QDomain Cancel QDomain.Growth
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {n m k a i j d b : ℕ} {X Y R Z q : ℚ}

theorem l_gap (x : Digit X) (y : Digit Y) (l : p X < p Y) : 2*p X < p Y := by
  rcases (level x.2).nonneg.1.eq_or_lt with h|h
  · omega
  obtain ⟨a,i,u⟩ := ray x h
  obtain ⟨b,j,v⟩ := ray y (h.trans l)
  rw [u.values.1,v.values.1] at l ⊢
  rcases lt_trichotomy a b with s|rfl|s
  · have := seed_gap u.base.1 v.base.1 u.base.2 s; omega
  · omega
  have := seed_gap v.base.1 u.base.1 v.base.2 s; omega

theorem eq7 (x : Digit X) (y : Digit Y) (h : 0 < p X) (e : p X = p Y) :
    padicValRat 7 X = padicValRat 7 Y := by
  obtain ⟨a,i,u⟩ := ray x h
  obtain ⟨b,j,v⟩ := ray y (h.trans_eq e)
  rw [u.values.2.2.1,v.values.2.2.1,eq_of_P u v e]

theorem p_mul (x : Digit X) (y : Digit Y) : p (X*Y) = p X+p Y :=
  padicValRat.mul x.1.ne' y.1.ne'
theorem p_div (x : Digit X) (y : Digit Y) : p (X/Y) = p X-p Y :=
  padicValRat.div x.1.ne' y.1.ne'
theorem p_pow (z : ℚ) (d : ℕ) : p (z^d) = d*p z := padicValRat.pow z
theorem G_pow (z : ℚ) (d : ℕ) : G (z^d) = d*G z := by
  rw [G,G,padicValRat.pow,padicValRat.pow,mul_sub]
theorem G_div (x : Digit X) (y : Digit Y) : G (X/Y) = G X-G Y := by
  rw [G,G,G,padicValRat.div x.1.ne' y.1.ne',padicValRat.div x.1.ne' y.1.ne']; ring

theorem nonneg_large (x : Digit X) (t : ℕ) [pr : Fact t.Prime] (ht : 265 < t) :
    0 ≤ padicValRat t X := by
  obtain ⟨_,u⟩ := entry_of_write x.2.real x.1
  obtain ⟨n,f⟩ := u.scaled
  have z := congrArg (padicValRat t) f
  have nd : ¬t ∣ 45 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 45) h; omega
  have v : padicValRat t (45:ℚ)=0 := by
    rw [← Nat.cast_ofNat (R:=ℚ) (n:=45),padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd]; rfl
  rw [padicValRat.mul (by decide) x.1.ne',v,zero_add,padicValRat.of_nat] at z
  omega

theorem _root_.ThreeFours.SingleDigit.Ray.source (x : Ray X b i) : ∃ m, Source X b m := by
  rcases x.classify with e|⟨m,e⟩
  · exact ⟨b,.inl ⟨rfl,e⟩⟩
  exact ⟨m,.inr e⟩

theorem mul_far (x : Digit X) (y : Digit Y) (z : Digit Z)
    (u : Ray X b i) (v : Ray Z a j) (ord : p Y ≤ p X) (lt : a<b)
    (ne : X≠Y) (link : Linked (X*Y) (Z^(2^k:ℕ))) (hd : 2 ≤ 2^k) : False := by
  have sz := link.p_eq (mul_pos x.1 y.1) (pow_pos z.1 _)
  rw [p_mul x y,p_pow,v.values.1,u.values.1] at sz
  have s : Ratio a b (↑(2^k:ℕ)) := by
    rw [u.values.1] at ord
    have := (level y.2).nonneg.1
    have t : f199 b ≤ 2*(2^k:ℕ)*f199 a := by
      rw [mul_assoc]; omega
    exact natural_ratio v.base u.base (by positivity) t (by omega)
  have f : Full (X*Y) b := by
    intro t _ ht g
    rw [padicValRat.mul x.1.ne' y.1.ne']
    exact add_pos_of_pos_of_nonneg (present u g) (nonneg_large y t ht)
  obtain ⟨n,t⟩ := outer_peak v u.base lt link (mul_pos x.1 y.1) z.1 f
  obtain ⟨m,a1⟩ := u.source
  obtain ⟨r,y1⟩ := entry_of_write y.2.real y.1
  have x1 := a1.entry u.base
  have e := link.height (mul_pos x.1 y.1) (pow_pos z.1 _)
  rw [J_mul x.1 y.1,J_pow] at e
  rcases lt_trichotomy m r with l|rfl|l
  · rw [add_comm] at e
    exact exclude_peak t v.base u.base hd s (window_diff y1 x1 l (a1.le.trans l.le) (.inl rfl)) e
  · obtain ⟨rfl,_⟩ := a1.same u y1 ne ord
    exact exclude_peak t v.base u.base hd s (window_same x1 y1 u.base.1) e
  exact exclude_peak t v.base u.base hd s (window_diff x1 y1 l a1.le (.inl rfl)) e

theorem div_far (x : Digit X) (y : Digit Y) (z : Digit Z)
    (u : Ray X b i) (v : Ray Z a j) (ord : p Y < p X) (lt : a<b)
    (link : Linked (X/Y) (Z^(2^k:ℕ))) (hd : 2 ≤ 2^k) : False := by
  have sz := link.p_eq (div_pos x.1 y.1) (pow_pos z.1 _)
  rw [p_div x y,p_pow,v.values.1,u.values.1] at sz
  have gf := link.g_eq (div_pos x.1 y.1) (pow_pos z.1 _)
  rw [G_div x y,G_pow,v.values.2.1,u.values.2.1] at gf
  have hy := ord
  rw [u.values.1] at hy
  have ny := (level y.2).nonneg.1
  have big := small_seeds v.base u.base lt sz gf y ny hy hd
  have bl := (show 265 ≤ D 24 by decide).trans big
  have s : Ratio a b (↑(2^k:ℕ)) := by
    have g := l_gap y x ord
    rw [u.values.1] at g
    exact natural_ratio v.base u.base (by positivity) (by rw [mul_assoc]; omega) (by omega)
  obtain ⟨m,a1⟩ := u.source
  obtain ⟨r,y1⟩ := entry_of_write y.2.real y.1
  have x1 := a1.entry u.base
  have e := link.height (div_pos x.1 y.1) (pow_pos z.1 _)
  rw [J_div x.1 y.1,J_pow] at e
  have jp : 0 < J X - J Y := e.symm ▸ (mul_pos (by positivity) v.positive)
  have m1 := big.trans a1.le
  have l : r < m := by
    by_contra! h
    rcases h.eq_or_lt with rfl|g
    · have ne : X≠Y := by intro f; rw [f] at ord; omega
      exact (a1.same u y1 ne ord.le).2.not_ge (sub_pos.mp jp).le
    have d := spreadJ y1 x1 g (m1.trans g.le)
    linarith
  rcases v.classify with f|⟨n,t⟩
  · rw [f] at e
    have cat : p Y=0 ∨ ∃ c i, Ray Y c i := ny.eq_or_lt.imp Eq.symm (ray y)
    have h := quotient_short v.base u.base lt big sz cat hy ny
    have d := spreadJ x1 y1 l m1
    linarith [W_mono a1.le]
  exact exclude_peak t v.base u.base hd s (window_diff x1 y1 l a1.le (.inr rfl)) e

theorem pair (x : Digit X) (y : Digit Y) (z : Digit Z) (hz : 0 < p Z) (ord : p Y ≤ p X)
    (e : Linked (X*Y) (Z^(2^k:ℕ)) ∨ Linked (X/Y) (Z^(2^k:ℕ))) : False := by
  have ny := (level y.2).nonneg.1
  have hd : 0 < (2^k:ℕ) := by positivity
  have hp := mul_pos (show (0:ℤ) < ↑(2^k:ℕ) by positivity) hz
  have vals : p X + p Y = (↑(2^k:ℕ):ℤ)*p Z ∨ p X - p Y = (↑(2^k:ℕ):ℤ)*p Z := by
    rcases e with e|e
    · have s := e.p_eq (mul_pos x.1 y.1) (pow_pos z.1 _)
      left; rwa [p_mul x y,p_pow] at s
    · have s := e.p_eq (div_pos x.1 y.1) (pow_pos z.1 _)
      right; rwa [p_div x y,p_pow] at s
  have px : 0 < p X := by omega
  by_cases small : (2:ℕ)^k=1
  · rw [small,pow_one] at e
    rw [small,Nat.cast_one,one_mul] at vals
    have eq : p X = p Z := by
      rcases lt_trichotomy (p X) (p Z) with l|l|l
      · have := l_gap x z l; omega
      · exact l
      have := l_gap z x l
      have := l_gap y x (by omega)
      omega
    exact Flat.excludes x y z hz eq (by omega) e
  have two : 2 ≤ 2^k := by omega
  have lt : p Z < p X := by
    have w := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ ↑(2^k:ℕ) by omega) hz.le
    by_contra! h
    have g : (2^k:ℕ) = 2 := by
      by_contra! f
      have := mul_lt_mul_of_pos_right (show (2:ℤ) < ↑(2^k:ℕ) by omega) hz
      omega
    rw [g] at e vals
    norm_num only [Nat.cast_ofNat] at vals
    have ex : p X = p Z := by omega
    have ey : p Y = p Z := by omega
    have a := e.resolve_right (fun b => by
      have t := b.p_eq (div_pos x.1 y.1) (pow_pos z.1 _)
      rw [p_div x y,p_pow] at t; norm_num at t; omega)
    apply a.seven (mul_pos x.1 y.1) (pow_pos z.1 _)
    rw [padicValRat.mul x.1.ne' y.1.ne',padicValRat.pow,eq7 x z px ex,eq7 y z (by omega) ey]
    norm_num; ring
  obtain ⟨a,j,v⟩ := ray z hz
  obtain ⟨b,i,u⟩ := ray x px
  have l : a < b := by
    rw [v.values.1,u.values.1] at lt
    by_contra! t
    rcases t.eq_or_lt with rfl|t
    · omega
    have := seed_gap u.base.1 v.base.1 u.base.2 t; omega
  rcases e with e|e
  · by_cases ne : X=Y
    · subst Y
      exact no_link_power z hz x (mul_pos x.1 x.1) e hd (u:=1) (v:=2) (by decide) (by
        rw [pow_one]; norm_num [sq])
    exact mul_far x y z u v ord l ne e two
  have g := e.p_eq (div_pos x.1 y.1) (pow_pos z.1 _)
  rw [p_div x y,p_pow] at g
  exact div_far x y z u v (by omega) l e two

end ThreeFours.NinetyOne.Geo
