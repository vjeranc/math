import Proofs.Expressions.Real.MinimumFor91.Balance

/-! The even low orbits. Modulo 73 the six labels are distinct at
each height, including after applying one more derangement. -/
namespace ThreeFours.NinetyOne.Geo.Tails
open Nat QDomain Cancel
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
local notation "D" => numDerangements
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable {n m : ℕ}

def base : Fin 6 → ℕ
  | 0 => 24
  | 1 => 720
  | 2 => factorial 9
  | 3 => factorial 24
  | 4 => 133496
  | _ => hop 6

def Track (n : ℕ) := ∃ i j, n = (hop^[j]) (base i)

theorem Track.next (h : Track n) : Track (hop n) := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨i,j+1,(Function.iterate_succ_apply' ..).symm⟩

theorem reach (w : Writes 1 n) (lo : ¬ 199 ∣ n) (ev : 2 ∣ n) (g : 8 ≤ n) : Track n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases b : 265 ≤ n
    · obtain ⟨m,wm,u⟩ := w.origin b
      have l := u.input b
      have lt := (u.bounds l).2.2
      rcases u with rfl|rfl
      · have : m < 199 := by
          by_contra! h
          exact lo (Nat.dvd_factorial (by decide : 0 < 199) h)
        have := wm.oneShape.natural.size
        obtain rfl|rfl|rfl : m=6 ∨ m=9 ∨ m=24 := by omega
        · exact ⟨1,0,by decide⟩
        · exact ⟨2,0,rfl⟩
        exact ⟨3,0,rfl⟩
      have od : m%2=1 := by have := derParity m; omega
      by_cases bm : 265 ≤ m
      · obtain ⟨t,wt,v⟩ := wm.origin bm
        have tl := v.input bm
        have tm := (v.bounds tl).2.2
        rcases v with rfl|rfl
        · have := Nat.dvd_factorial (by decide : 0 < 2) (show 2 ≤ t by omega)
          omega
        have te : 2 ∣ t := by have := derParity t; omega
        by_cases small : t < 8
        · have := wt.oneShape.natural.size
          obtain rfl : t=6 := by omega
          exact ⟨5,0,rfl⟩
        have nz : ¬199 ∣ t := by
          intro f
          have big : 265 ≤ t := by have := wt.oneShape.natural.size; omega
          obtain ⟨c,e,_⟩ := multiplier big te
          exact lo (show 199 ∣ hop t by rw [e]; exact dvd_mul_of_dvd_left f _)
        exact (ih t (by omega) wt nz te (by omega)).next
      have := wm.oneShape.natural.size
      obtain rfl : m=9 := by omega
      exact ⟨4,0,by decide⟩
    have := w.oneShape.natural.size
    obtain rfl : n=24 := by omega
    exact ⟨0,0,rfl⟩

structure State where
  id : Fin 6
  height : ℕ
  x : ℕ
  y : ℕ
  deriving DecidableEq, Repr, Lean.ToExpr

def seed (i : Fin 6) : State :=
  match i with
  | 0 => ⟨i,3,24,2⟩
  | 1 => ⟨i,4,136,16⟩
  | 2 => ⟨i,7,70,12⟩
  | 3 => ⟨i,22,106,0⟩
  | 4 => ⟨i,3,52,0⟩
  | _ => ⟨i,3,90,0⟩

def cut (n : ℕ) := if n < 24 then n else 24 + n%4
def after (n : ℕ) := if n = 27 then 24 else n+1
theorem after_cut (n : ℕ) : after (cut n) = cut (n+1) := by
  unfold cut after; split_ifs <;> omega

def step (s : State) : State :=
  ⟨s.id,after s.height,derMod 146 (derMod 146 s.x),derMod 22 (derMod 22 s.y)⟩

def states : List State := eval% ((List.finRange 6).flatMap fun i =>
   (List.range 28).map fun j => (step^[j]) (seed i)).eraseDups

def tracks (i : Fin 6) (n : ℕ) := State.mk i (cut (padicValNat 2 n)) (n%146) (n%22)

theorem initial (i : Fin 6) : tracks i (base i) = seed i ∧
    padicValNat 2 (base i) = (seed i).height ∧ 8 ∣ base i ∧ 0 < base i := by
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals
    change tracks 5 (D (D 6)) = seed 5 ∧ padicValNat 2 (D (D 6)) = (seed 5).height ∧
      8 ∣ D (D 6) ∧ 0 < D (D 6)
    rw [show D 6=265 by decide]
    have md (p : ℕ) (h : 0 < p) (e : Even p) := der_period p 265 h e
    have r : D 265 % 16 = 8 := by rw [md 16 (by decide) (by decide)]; decide +kernel
    have n : D 265 ≠ 0 := by omega
    have k : padicValNat 2 (D 265) = 3 := by
      have t := (padicValNat_dvd_iff_le (p:=2) (n:=3) n).mp (by norm_num; omega)
      have v : ¬ 2^4 ∣ D 265 := by norm_num; omega
      rw [padicValNat_dvd_iff_le n] at v
      omega
    refine ⟨?_,k,by omega,by omega⟩
    rw [tracks,k,md 146 (by decide) (by decide),md 22 (by decide) (by decide)]
    decide +kernel

theorem closed : (∀ i : Fin 6, seed i ∈ states) ∧ ∀ s ∈ states, step s ∈ states ∧
    (s.y ≠ 0 → s.height < 22) := by decide +kernel

theorem apart : ∀ s ∈ states, ∀ t ∈ states, s.height = t.height →
    (s.x%73=t.x%73 ∨ derMod 146 s.x%73 = derMod 146 t.x%73) → s.id=t.id := by
  decide +kernel

theorem next_val (big : 8 ≤ n) (ev : 8 ∣ n) :
    8 ∣ hop n ∧ 8 ≤ hop n ∧ padicValNat 2 (hop n) = padicValNat 2 n + 1 ∧
      (11 ∣ n → padicValNat 11 n < padicValNat 11 (hop n)) := by
  have lg := (UnaryPair.bounds (m:=n) (.inr rfl) (by omega)).2.2
  have l := (UnaryPair.bounds (m:=D n) (.inr rfl) (by omega)).2.2
  have h : 8 ≤ hop n := by unfold hop; omega
  by_cases b : 265 ≤ n
  · obtain ⟨c,f,_,v⟩ := multiplier b (by omega)
    have two : c % 4 = 2 := by rw [← ZMod.val_natCast,v 4 (by decide) ev]; decide +kernel
    refine ⟨by rw [f]; exact dvd_mul_of_dvd_left ev _,h,?_,?_⟩
    · rw [f,padicValNat.mul (by omega) (by omega),val_one (c:=c) (by decide) two]
    intro d
    have e : 11 ∣ c := by rw [← ZMod.natCast_eq_zero_iff,v 11 (by decide) (by omega)]; decide +kernel
    rw [f,padicValNat.mul (by omega) (by omega)]
    have := (dvd_iff_padicValNat_ne_zero (show c ≠ 0 by omega)).mp e
    omega
  have dn := der_even (show n%2=0 by omega)
  have f : D n-1 = n * D (n-1) := by omega
  obtain ⟨u,hu⟩ : ∃ u, D n = u+2 := ⟨D n-2,by omega⟩
  have r : u+1 = n * D (n-1) := by omega
  have nz : ¬ 2 ∣ D u + D (u+1) := by have := derParity u; have := derParity (u+1); omega
  have e : hop n = n * (D (n-1)*(D u+D (u+1))) := by
    rw [hop,hu,numDerangements_add_two,r,mul_assoc]
  have two := prev4 (show n%8=0 by omega) (by omega)
  refine ⟨by rw [e]; exact dvd_mul_of_dvd_left ev _,h,?_,?_⟩
  · rw [e,padicValNat.mul (by omega) (by exact mul_ne_zero (by omega) (by omega)),
      padicValNat.mul (by omega) (by omega),val_one (c:=D (n-1)) (by decide) two,padicValNat.eq_zero_of_not_dvd nz]
  intro d
  have div : 11 ∣ D (u) + D (u+1) := by
    have m : 22 ∣ u+1 := by rw [r]; exact dvd_mul_of_dvd_left (by omega) _
    rw [← (Nat.dvd_mod_iff (by decide : 11 ∣ 22)),Nat.add_mod,der_period 22 _ (by decide) (by decide),
      der_period 22 _ (by decide) (by decide),show u%22=21 by omega,show (u+1)%22=0 by omega]
    decide
  rw [e,padicValNat.mul (by omega) (by exact mul_ne_zero (by omega) (by omega)),
    padicValNat.mul (by omega) (by omega)]
  have := (dvd_iff_padicValNat_ne_zero (show D u+D (u+1) ≠ 0 by omega)).mp div
  omega

theorem orbit (i : Fin 6) (j : ℕ) :
    let n := (hop^[j]) (base i)
    tracks i n ∈ states ∧ padicValNat 2 n = (seed i).height + j ∧
    8 ∣ n ∧ 8 ≤ n ∧ padicValNat 2 n ≤ padicValNat 11 n + 22 := by
  induction j with
  | zero =>
    obtain ⟨r,h,e,b⟩ := initial i
    have := (by decide : ∀ i : Fin 6, (seed i).height ≤ 22) i
    simp only [Function.iterate_zero_apply,r,h,add_zero]
    exact ⟨closed.1 _,trivial,e,by omega,by omega⟩
  | succ j ih =>
    let n := (hop^[j]) (base i)
    rw [Function.iterate_succ_apply']
    change tracks i (hop n) ∈ states ∧ padicValNat 2 (hop n) = _ ∧ 8 ∣ hop n ∧ 8 ≤ hop n ∧ _
    obtain ⟨r,h,e,b,f⟩ := ih
    obtain ⟨u,t,l,g⟩ := next_val b e
    have a : tracks i (hop n) = step (tracks i n) := by
      unfold tracks step
      dsimp only
      rw [l,← after_cut,hop,der_period 146 (D n) (by decide) (by decide),
        der_period 146 n (by decide) (by decide),der_period 22 (D n) (by decide) (by decide),
        der_period 22 n (by decide) (by decide)]
    refine ⟨a.symm ▸ (closed.2 _ r).1,by unfold n; omega,u,t,?_⟩
    by_cases z : 11 ∣ n
    · have := g z; omega
    have nz : (tracks i n).y ≠ 0 := by change n%22 ≠ 0; omega
    have m : cut (padicValNat 2 n) < 22 := (closed.2 _ r).2 nz
    unfold cut at m
    unfold n at m
    split_ifs at m <;> omega

theorem Track.bound (u : Track n) : padicValNat 2 n ≤ padicValNat 11 n + 22 := by
  obtain ⟨i,j,rfl⟩ := u
  exact (orbit i j).2.2.2.2

theorem unique (u : Track n) (v : Track m) (h : padicValNat 2 n = padicValNat 2 m)
    (e : n%73=m%73 ∨ D n%73=D m%73) : n=m := by
  obtain ⟨i,j,rfl⟩ := u
  obtain ⟨a,b,rfl⟩ := v
  obtain ⟨r,f,_⟩ := orbit i j
  obtain ⟨s,g,_⟩ := orbit a b
  have eq : i=a := by
    refine apart _ r _ s (congrArg cut h) ?_
    simp only [tracks,← der_period _ _ (by decide : 0 < 146) (by decide : Even 146),
      Nat.mod_mod_of_dvd _ (by decide : 73 ∣ 146)]
    exact e
  subst a
  rw [show j=b by omega]

end ThreeFours.NinetyOne.Geo.Tails
