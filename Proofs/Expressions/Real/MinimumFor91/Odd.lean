import Proofs.Expressions.Real.MinimumFor91.LowPair

namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel Checks Tails
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 73) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {X Y R : ℚ} {n m j : ℕ}

def Origin (n : ℕ) := n=0 ∨ (Writes 1 n ∧ 8 ≤ n ∧ 8 ∣ n)
abbrev Special (n : ℕ) := n ∈ [3,9,265]

theorem odd_form (w : Writes 1 n) (o : ¬2 ∣ n) :
    Special n ∨ ∃ m, Origin m ∧ n=D m := by
  by_cases b : 265 ≤ n
  · obtain ⟨m,wm,u⟩ := w.origin b
    have l := u.input b
    rcases u with rfl|rfl
    · exact (o (Nat.dvd_factorial (by decide) (by omega))).elim
    by_cases g : 8 ≤ m
    · have h := wm.oneShape.natural.mod8 g
      have := derParity m
      exact .inr ⟨m,.inr ⟨wm,g,by omega⟩,rfl⟩
    have := wm.oneShape.natural.size
    obtain rfl : m=6 := by omega
    left; decide
  have := w.oneShape.natural.size
  obtain rfl|rfl|rfl : n=1 ∨ n=3 ∨ n=9 := by omega
  · exact .inr ⟨0,.inl rfl,rfl⟩
  all_goals left; decide

theorem Origin.eight (a : Origin n) : n%8=0 := by unfold Origin at a; omega
theorem Origin.res (a : Origin n) : D n%16=1 := der_even16 a.eight

theorem lift_small (s : Special m) (w : Writes 1 n) (o : ¬2 ∣ n) (e : m%512=n%512) : m=n := by
  have h : m%16 ≠ 1 ∧ m < 512 := (show ∀ x ∈ [3,9,265], x%16 ≠ 1 ∧ x < 512 by decide) _ s
  rcases odd_form w o with t|⟨a,u,rfl⟩
  · have l : n < 512 := (show ∀ x ∈ [3,9,265], x < 512 by decide) _ t
    omega
  have := u.res
  omega

theorem odd_nat (x : Digit X) (h : p X=0) (e : padicValRat 2 X=0) :
    ∃ n : ℕ, X=n ∧ Writes 1 n ∧ ¬2 ∣ n := by
  rcases split_low x h with a|a|⟨n,rfl,_,d,l⟩
  · have := codes.1 _ a; omega
  · exact a
  have := high2 d l; omega

theorem Chord.origins (c : Chord X Y R j) (h : Close R j) (u : p X=0) (v : p Y=0) :
    ∃ n m, Origin n ∧ Origin m ∧ X=D n ∧ Y=D m ∧ m<n ∧ D n%73=D m%73 := by
  obtain ⟨vx,vy,f⟩ := c.odd h u v
  obtain ⟨x,rfl,wx,ox⟩ := odd_nat c.x u vx
  obtain ⟨y,rfl,wy,oy⟩ := odd_nat c.y v vy
  have l : y<x := by exact_mod_cast c.lt
  rw [← Nat.cast_sub l.le,padicValRat.of_nat] at f
  have d : 512 ∣ x-y := (padicValNat_dvd_iff_le (p:=2) (n:=9) (by omega : x-y ≠ 0)).mpr (by omega)
  have e : y%512=x%512 := (Nat.modEq_iff_dvd' l.le).mpr d
  obtain ⟨n,a,rfl⟩ := (odd_form wx ox).resolve_left (fun s => l.ne' (lift_small s wy oy e.symm))
  obtain ⟨m,b,rfl⟩ := (odd_form wy oy).resolve_left (fun s => l.ne (lift_small s wx ox e))
  refine ⟨n,m,a,b,rfl,rfl,?_,(ZMod.natCast_eq_natCast_iff _ _ 73).mp
    (c.same h.marked _ _ (Rep.nat _) (Rep.nat _))⟩
  by_contra! r
  have ne : n ≠ m := by rintro rfl; omega
  have lo : 8 ≤ m := by have := b; unfold Origin at this; omega
  have g : D n ≤ n.factorial := by
    rcases a with rfl|⟨_,u,_⟩
    · decide
    have := der_bounds (show 3 ≤ n by omega); omega
  have lo' := Nat.factorial_le (show n+1 ≤ m by omega)
  have d := der_bounds (show 3 ≤ m by omega)
  rw [factorial_succ] at lo'
  rcases a with rfl|⟨_,u,_⟩
  · have := Nat.factorial_le lo
    rw [show factorial 8=40320 by decide] at this
    rw [show D 0=1 by decide] at l
    omega
  have := Nat.mul_le_mul_right n.factorial (show 3 ≤ n+1 by omega)
  omega

theorem orbit_73 (a : Track n) : D n%73 ≠ 1 := by
  obtain ⟨i,b,rfl⟩ := a
  have test : ∀ s ∈ states, derMod 146 s.x%73 ≠ 1 := by decide +kernel
  have g := test _ (Tails.orbit i b).1
  simp only [tracks,← der_period _ _ (by decide : 0 < 146) (by decide : Even 146),
    Nat.mod_mod_of_dvd _ (by decide : 73 ∣ 146)] at g
  exact g

theorem Origin.classify (a : Origin n) :
    (D n%73 = 1 ∧ (n=0 ∨ (Digit n ∧ 0 < p n))) ∨ (D n%73 ≠ 1 ∧ Track n ∧ 8 ∣ n ∧ 0 < n) := by
  rcases a with rfl|⟨w,l,ev⟩
  · exact .inl ⟨by decide,.inl rfl⟩
  by_cases d : 199 ∣ n
  · have px : 0 < p n := by
      unfold p
      rw [padicValRat.of_nat]
      have := (dvd_iff_padicValNat_ne_zero (show n ≠ 0 by omega)).mp d
      omega
    have x : Digit n := ⟨by positivity,by simpa [Atom] using w⟩
    obtain ⟨a,i,t⟩ := ray x px
    have e : n = path a i := by exact_mod_cast t.eq
    have dv : 73 ∣ n := by
      rw [e]; exact (Nat.dvd_factorial (by decide) (show 73 ≤ a by have := t.base.2; omega)).trans
        (path_dvd t.base.2 _)
    refine .inl ⟨?_,.inr ⟨x,px⟩⟩
    rw [der_even (show n%2=0 by omega),Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd dv]
    norm_num
  have t := reach w d (by omega) l
  exact .inr ⟨orbit_73 t,t,ev,by omega⟩

theorem der_prev (hn : 0 < n) (en : 8 ∣ n) :
    0 < (D n:ℚ)-1 ∧ padicValRat 2 ((D n:ℚ)-1) = padicValRat 2 (n:ℚ)+1 ∧
    padicValRat 11 (n:ℚ) ≤ padicValRat 11 ((D n:ℚ)-1) := by
  have two := prev4 (show n%8=0 by omega) hn
  have z : 0 < D (n-1) := by omega
  rw [der_even (show n%2=0 by omega),Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    Nat.cast_mul,padicValRat.mul (by positivity) (by positivity),padicValRat.mul (by positivity) (by positivity)]
  have l : padicValRat 2 (D (n-1):ℚ)=1 := by
    rw [padicValRat.of_nat,val_one (by decide) two]; rfl
  rw [l,padicValRat.of_nat (p:=11) (n:=D (n-1))]
  exact ⟨by positivity,rfl,by omega⟩

theorem Chord.low_orbits (c : Chord (D n) (D m) R j) (h : Close R j)
    (u : p (D n)=0) (v : p (D m)=0) (l : m < n) (e : D n%73=D m%73)
    (x : Track n) (y : Track m) (en : 8 ∣ n) (em : 8 ∣ m) (hm : 0 < m) : False := by
  obtain ⟨_,_,f⟩ := c.odd h u v
  have neq : padicValNat 2 n ≠ padicValNat 2 m :=
    fun z => l.ne' (Tails.unique x y z (.inr e))
  obtain ⟨hn,x2,x11⟩ := der_prev (hm.trans l) en
  obtain ⟨hm',y2,y11⟩ := der_prev hm em
  have id : ((D n:ℚ)-1)-((D m:ℚ)-1) = (D n:ℚ)-D m := by ring
  have dif := diffval 2 hn.ne' hm'.ne' (show (D n:ℚ)-1 ≠ (D m:ℚ)-1 by linarith [c.lt])
    (by rw [x2,y2,padicValRat.of_nat,padicValRat.of_nat]; omega)
  have low := diffmin 11 (show (D n:ℚ)-1 ≠ (D m:ℚ)-1 by linarith [c.lt])
  rw [id,x2,y2] at dif
  rw [id] at low
  have bx : padicValRat 2 n ≤ padicValRat 11 n + 22 := by
    rw [padicValRat.of_nat,padicValRat.of_nat]; exact_mod_cast x.bound
  have by' : padicValRat 2 m ≤ padicValRat 11 m + 22 := by
    rw [padicValRat.of_nat,padicValRat.of_nat]; exact_mod_cast y.bound
  have v11 : padicValRat 11 (D n:ℚ)=0 := by
    have h1 := padicValRat.add_eq_min (p:=11)
      (show (D n:ℚ)-1+1 ≠ 0 by rw [sub_add_cancel]; exact c.x.1.ne') hn.ne' one_ne_zero
      (by rw [padicValRat.one]; omega)
    rw [sub_add_cancel,padicValRat.one,min_eq_right (by omega)] at h1
    exact h1
  have sn := c.odd h u v
  have hd : 0 < (↑(2^j:ℕ):ℤ) := by positivity
  have a := (c.lift 2 sn.1 (by have := h.two; omega)).2 (by decide +kernel)
  have b := (c.lift 11 v11 h.eleven).1 (by decide +kernel)
  have g := h.gap
  unfold G at g
  have r : padicValRat 2 ((D n:ℚ)-D m) - padicValRat 11 ((D n:ℚ)-D m) ≤ 23 := by omega
  have k := mul_le_mul_of_nonneg_left r hd.le
  rw [mul_sub] at k
  have := mul_nonneg hd.le (Int.natCast_nonneg j)
  omega

theorem Chord.predecessors (c : Chord X Y R j) (h : Close R j) (u : p X=0) (v : p Y=0) :
    ∃ n m : ℕ, X=D n ∧ Y=D m ∧ m<n ∧ (Digit n ∧ 0 < p n) ∧ (m=0 ∨ (Digit m ∧ 0 < p m)) := by
  obtain ⟨n,m,a,b,rfl,rfl,l,e⟩ := c.origins h u v
  rcases a.classify with ⟨r,z|z⟩|⟨r,x,en,hn⟩
  · omega
  · exact ⟨n,m,rfl,rfl,l,z,(b.classify.resolve_right (fun g => g.1 (e.symm.trans r))).2⟩
  obtain ⟨_,y,em,hm⟩ := b.classify.resolve_left (fun g => r (e.trans g.1))
  exact (c.low_orbits h u v l e x y en em hm).elim

end ThreeFours.NinetyOne.Geo
