import Proofs.Expressions.Real.MinimumFor91.Same

/-! Exclude the last rational sum by considering the 199-adic valuations
of its two summands and the spacing of their predecessors. -/
namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel QDomain.Growth
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {n m k a i j d b : ℕ} {X Y R Z q : ℚ}

theorem no_split_of_positive_valuations (s : Split R X Y) (x : Digit X) (y : Digit Y) (z : Digit Z)
    (lt : Y<X) (px : 0 < p X) (py : 0 < p Y) (hz : 0 < p Z) (hr : 0 < R)
    (h : Linked R (Z^(2^k:ℕ))) : False := by
  obtain ⟨a,t,v⟩ := ray z hz
  obtain ⟨b,i,u⟩ := ray x px
  obtain ⟨d,j,w⟩ := ray y py
  by_cases same : p X=p Y
  · obtain rfl := eq_of_P u w same
    exact same_end s u w v x y z lt hr h
  obtain ⟨f,g⟩ := split_gap x y px py same s hr
  obtain ⟨wb,bnd⟩ := split_seed u w v z same hr h f g
  obtain ⟨m,src⟩ := u.source
  obtain ⟨_,ey⟩ := entry_of_write y.2.real y.1
  have lg := u.base.2.trans src.le
  have y7 := v_bounds 7 d (by decide)
  have x7 := v_bounds 7 b (by decide)
  rw [u.values.2.2.1,w.values.2.2.1] at g
  have sz := sum_size (src.entry u.base) ey lg lt s
  have bound : padicValRat 7 R ≤ m := by have := src.le; omega
  have win := sum_window ((src.entry u.base).big (by omega)).2.1 lg
    ((min_le_left b d).trans src.le) hr sz ⟨by omega,bound⟩
  exact sum_end v z hr h wb (s.full hr u w) bnd win

theorem after_full (x : Top n) (y : m=0 ∨ Top m) (l : m < n)
    (f : Full ((n:ℚ)-m) b) : Full ((D n:ℚ)-D m) b := by
  have g : 8 ≤ n := by have := x.big; omega
  have ev : 2 ∣ m := y.elim (fun h => h.symm ▸ dvd_zero _) (fun t => t.dv (by decide))
  obtain ⟨c,e,h,_⟩ := secant g l (x.dv (by decide)) ev
  intro t pr ht lt
  have u := f t ht lt
  rw [← Nat.cast_sub l.le] at u
  rw [← Nat.cast_sub (der_gt l g).le,e,Nat.cast_mul,padicValRat.mul
    (by exact_mod_cast (show n-m ≠ 0 by omega)) (by positivity),padicValRat.of_nat (n:=c)]
  omega

theorem after_end (x : Top n) (y : m=0 ∨ Top m) (l : m<n)
    (z : Digit Z) (hz : 0 < p Z) (hr : 0 < (D n:ℚ)-D m)
    (h : Linked ((D n:ℚ)-D m) (Z^(2^k:ℕ))) : False := by
  obtain ⟨a,t,v⟩ := ray z hz
  obtain ⟨b,i,u⟩ := ray x.1 x.2
  obtain ⟨f,g,r⟩ := x.vals y l
  have lg := x.big
  have hm : D m ≤ m.factorial := by
    rcases y with rfl|u
    · decide
    have := der_bounds (show 3 ≤ m by have := u.big; omega)
    omega
  have bound : (n.factorial:ℚ) ≤ 6*((D n:ℚ)-D m) ∧ (D n:ℚ)-D m ≤ 2*n.factorial := by
    have m1 := Nat.factorial_le (show m+1 ≤ n by omega)
    rw [factorial_succ] at m1
    have u1 : 6*D m ≤ n.factorial := by
      by_cases r : 5 ≤ m
      · exact (Nat.mul_le_mul (by omega : 6 ≤ m+1) hm).trans m1
      have := (Nat.factorial_le (show m ≤ 5 by omega))
      have := Nat.factorial_le (show 6 ≤ n by omega)
      rw [show factorial 6=720 by decide] at this
      have b : m.factorial ≤ 120 := by exact (Nat.factorial_le (show m ≤ 5 by omega))
      omega
    have x1 := der_bounds (show 3 ≤ n by omega)
    have u2 : 6*(D m:ℚ) ≤ n.factorial := by exact_mod_cast u1
    have h1 : (n.factorial:ℚ) ≤ 3*D n := by exact_mod_cast x1.1
    have h2 : 5*(D n:ℚ) ≤ 2*n.factorial := by exact_mod_cast x1.2
    constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) (D m)]
  have vv : 0 ≤ padicValRat 7 ((D n:ℚ)-D m) ∧ padicValRat 7 ((D n:ℚ)-D m) ≤ n := by
    rw [g,← Nat.cast_sub l.le,padicValRat.of_nat]
    have w := Nat.le_of_dvd (by omega : 0 < n-m) (pow_padicValNat_dvd (p:=7))
    have z := Nat.lt_pow_self (by decide : 1 < 7) (n:=padicValNat 7 (n-m))
    omega
  have bn : b ≤ n := by
    have e : n = path b i := by exact_mod_cast u.eq
    rw [e]; exact (Nat.self_le_factorial _).trans (path_le u.base.2 _)
  have win (c : ℕ) (l : c ≤ n) := sum_window x.write lg l hr bound vv
  rcases y with rfl|w
  · rw [Nat.cast_zero,sub_zero] at f g
    have full : Full ((n:ℚ)-(0:ℕ)) b := by
      rw [Nat.cast_zero,sub_zero]
      exact fun _ _ _ l => present u l
    exact sum_end v z hr h u.base (after_full x (.inl rfl) l full)
      (seed_p u v z hr h f g) (win b bn)
  obtain ⟨d,j,s⟩ := ray w.1 w.2
  have sub : Split ((n:ℚ)-m) n m := .inr rfl
  have hn : 0 < (n:ℚ)-m := sub_pos.mpr (by exact_mod_cast l)
  have full := after_full x (.inr w) l (sub.full hn u s)
  by_cases eq : p n = p m
  · obtain rfl := eq_of_P u s eq
    have q := (sub.same u s x.1 w.1 (by exact_mod_cast l) hn).1
    have e := h.g_eq hr (pow_pos z.1 _)
    rw [r,q,s.values.2.1,G_pow,v.values.2.1] at e
    have ne (sm : (2:ℕ)^k = 1) : False := by
      rw [sm,Nat.cast_one,one_mul] at e
      rcases lt_trichotomy b a with l|rfl|l
      · exact (Ggap u.base v.base l).ne e
      · omega
      have := Ggap v.base u.base l; omega
    rw [min_self] at full
    exact sum_end v z hr h u.base full (seed_g u.base v.base (.inr e.symm) ne) (win b bn)
  have p := split_gap x.1 w.1 x.2 w.2 eq sub hn
  obtain ⟨wb,bnd⟩ := split_seed u s v z eq hr h (f.trans p.1) (g.trans p.2)
  exact sum_end v z hr h wb full bnd (win _ ((min_le_left _ _).trans bn))

theorem no_final_sum (g : LastSum) : False := by
  obtain ⟨k,X,Y,R,Z,x,y,lt,z,hz,hr,s,h⟩ := g
  have hx := (level x.2).nonneg.1
  have hy := (level y.2).nonneg.1
  have pR := h.high hr z.1 hz (by positivity)
  have same : 0 < p X ∧ 0 < p Y ∨ p X=0 ∧ p Y=0 := by
    by_cases ne : p X=p Y
    · omega
    have eq : p R = min (p X) (p Y) := s.val x y hr ne
    omega
  rcases same with a|⟨u,v⟩
  · exact no_split_of_positive_valuations s x y z lt a.1 a.2 hz hr h
  obtain ⟨b,j,t⟩ := ray z hz
  have big := t.base.2
  have c := close t z h hr (by positivity) (j:=0) (by norm_num; omega)
  rcases s with rfl|rfl
  · obtain ⟨_,a1⟩ := entry_of_write x.2.real x.1
    obtain ⟨_,a2⟩ := entry_of_write y.2.real y.1
    have f : 4 ≤ V (X+Y) := by
      have e := c.two
      norm_num at e
      unfold V
      exact_mod_cast (show (4:ℤ) ≤ padicValRat 2 (X+Y) by omega)
    have := add_high ⟨x.1.le,x.2⟩ ⟨y.1.le,y.2⟩ a1 a2 f (.inl (by unfold P; exact_mod_cast pR))
    omega
  have w : Chord X Y (X-Y) 0 := by
    refine ⟨x,y,lt,hr,Y/X,?_,?_⟩
    · rw [pow_zero,pow_one,mul_div_cancel₀ _ x.1.ne']
    rw [pow_zero,pow_one,mul_sub,mul_one,mul_div_cancel₀ _ x.1.ne']
  obtain ⟨n,m,rfl,rfl,l,un,um⟩ := w.predecessors c u v
  exact after_end un um l z hz hr h

alias native := no_split_of_positive_valuations
alias no_sum := no_final_sum

end ThreeFours.NinetyOne.Geo
