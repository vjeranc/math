import Proofs.Expressions.Real.MinimumFor91.Reduction

namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "D" => numDerangements
variable {n m k a i j r d b : ℕ}

theorem from_one (h : 0 < n) : D (n+1) = n*(D (n-1)+D n)+0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [numDerangements_add_two]; rfl

theorem secant_one (g : 8 ≤ n) (l : m < n) (p : 0 < m) (dn : 98 ∣ n) (dm : 98 ∣ m) :
    ∃ c : ℕ, D (n+1)-D (m+1)=(n-m)*c ∧ c ≡ 2 [MOD 49] := by
  have ev : Even (n-m) := Nat.even_iff.mpr (by omega)
  have h : m ≡ n [MOD n-m] := (Nat.modEq_iff_dvd' l.le).mpr (dvd_refl _)
  have big := der_gt (show m+1 < n+1 by omega) (by omega)
  obtain ⟨c,e⟩ := (Nat.modEq_iff_dvd' big.le).mp (der_congr (by omega) ev (h.add_right 1))
  have b := slope l (from_one p) (from_one (by omega : 0 < n))
    e big.le (by omega : 49 ∣ m) (fun u =>
      (der_congr (by omega) ev (h.sub u (by omega) (Nat.ModEq.refl 1))).add (der_congr (by omega) ev h))
  refine ⟨c,e,b.trans ?_⟩
  change (D (n-1)+D n)%49=2%49
  rw [← Nat.mod_mod_of_dvd _ (show 49 ∣ 98 by decide),Nat.add_mod (D (n-1)) (D n) 98,
    der_period 98 _ (by decide) (by decide),der_period 98 n (by decide) (by decide),
    prev (by omega) (by decide) dn,Nat.mod_eq_zero_of_dvd dn]
  decide +kernel

theorem hop_slope (g : 265 ≤ n) (l : m < n) (p : 265 ≤ m) (dn : 98 ∣ n) (dm : 98 ∣ m) :
    ∃ c : ℕ, hop n-hop m=(n-m)*c ∧ c ≡ 2 [MOD 49] := by
  obtain ⟨c,e,_,k⟩ := secant (by omega) l (by omega) (by omega)
  have r : c ≡ 1 [MOD 49] :=
    (k 49 (by decide) dn dm).trans (by decide +kernel)
  have a : 98 ∣ D n-1 := by
    rw [der_even (by omega : n%2=0),Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left dn _
  have b : 98 ∣ D m-1 := by
    rw [der_even (by omega : m%2=0),Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left dm _
  have hi := der_gt l (by omega)
  have lg := (UnaryPair.bounds (m:=m) (.inr rfl) (by omega)).2.2
  obtain ⟨z,f,q⟩ := secant_one (by omega) (by omega) (by omega) a b
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),show D n-1-(D m-1)=D n-D m by omega,e,
    mul_assoc] at f
  exact ⟨_,f,(r.mul q).trans (by decide)⟩

theorem slope_iter (ha : 265 ≤ a) (lt : j < i) (s : ℕ) :
    ∃ c : ℕ, path a (i+s) - path a (j+s) = (path a i-path a j)*c ∧ c ≡ 2^s [MOD 49] := by
  induction s with
  | zero => exact ⟨1,by simp,by rw [pow_zero]⟩
  | succ s ih =>
    obtain ⟨c,e,r⟩ := ih
    have d (k : ℕ) : 98 ∣ path a k := (show 98 ∣ (265:ℕ).factorial by decide).trans
      ((Nat.factorial_dvd_factorial ha).trans (path_dvd ha k))
    obtain ⟨b,f,v⟩ := hop_slope (path_big ha (i+s)).1 (path_inc ha (show j+s < i+s by omega))
      (path_big ha (j+s)).1 (d _) (d _)
    refine ⟨c*b,?_,by rw [pow_succ]; exact r.mul v⟩
    rw [show path a (i+(s+1))=hop (path a (i+s)) from Function.iterate_succ_apply' ..,
      show path a (j+(s+1))=hop (path a (j+s)) from Function.iterate_succ_apply' ..,
      f,e,mul_assoc]

theorem path_factor (ha : 265 ≤ a) (i s : ℕ) :
    ∃ c : ℕ, path a (i+s)=path a i*c ∧ c ≡ 2^s [MOD 49] ∧ c ≡ 2^s [MOD 7] ∧
    (0 < s → 11 ∣ c) := by
  induction s with
  | zero => exact ⟨1,by simp,by rw [pow_zero],by rw [pow_zero],by omega⟩
  | succ s ih =>
    obtain ⟨c,e,h,l,_⟩ := ih
    obtain ⟨g,f⟩ := path_big ha (i+s)
    obtain ⟨u,v,_,w⟩ := multiplier g f
    have d {q : ℕ} (dd : q ∣ (265:ℕ).factorial) : q ∣ path a (i+s) :=
      dd.trans ((Nat.factorial_dvd_factorial ha).trans (path_dvd ha _))
    have r : u ≡ 2 [MOD 49] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ 49).mp
      rw [w 49 (by decide) (d (by decide))]
      decide +kernel
    have b : 11 ∣ u := by
      rw [← ZMod.natCast_eq_zero_iff,w 11 (by decide) (d (by decide))]
      decide +kernel
    refine ⟨c*u,?_,?_,?_,fun _ => dvd_mul_of_dvd_right b _⟩
    · rw [show path a (i+(s+1))=hop (path a (i+s)) from Function.iterate_succ_apply' ..,v,e,mul_assoc]
    · rw [pow_succ]; exact h.mul r
    rw [pow_succ]; exact l.mul (r.of_dvd (by decide))

def series (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => series x k + x^k

theorem stride (ha : 265 ≤ a) (hr : 0 < r) (i s : ℕ) :
    ∃ c : ℕ, path a (i+r*s)-path a i = (path a (i+r)-path a i)*c ∧
    c ≡ series (2^r) s [MOD 49] := by
  induction s with
  | zero => exact ⟨0,by simp,by rw [series]⟩
  | succ s ih =>
    obtain ⟨c,e,h⟩ := ih
    obtain ⟨u,v,w⟩ := slope_iter ha (show i < i+r by omega) (r*s)
    refine ⟨c+u,?_,?_⟩
    · rw [mul_add _ c u,← e,← v,show i+r*(s+1) = i+r+r*s by ring]
      have := (path_inc ha).monotone (show i ≤ i+r*s by omega)
      have := (path_inc ha).monotone (show i+r*s ≤ i+r+r*s by omega)
      omega
    rw [series,← pow_mul]
    exact h.add w

theorem series_mod (s : ℕ) (g : 3 ∣ s) : series (2^s) 7 %49 = 7 := by
  have mod : 2^s ≡ 1 [MOD 7] := by
    obtain ⟨j,rfl⟩ := g
    rw [pow_mul]
    exact ((by decide : 2^3 ≡ 1 [MOD 7]).pow j).trans (by rw [one_pow])
  have test : ∀ i : Fin 49, i.val%7=1 → series i.val 7%49=7 := by decide +kernel
  have eq (n : ℕ) : series (2^s) n ≡ series (2^s%49) n [MOD 49] := by
    induction n with
    | zero => exact Nat.ModEq.refl _
    | succ n ih =>
      rw [series,series]
      exact ih.add ((show 2^s ≡ 2^s%49 [MOD 49] from (Nat.mod_mod _ _).symm).pow n)
  exact (show _%49=_%49 from eq 7).trans (test ⟨_,Nat.mod_lt _ (by decide : 0 < 49)⟩
    (by change 2^s%49%7=1; rw [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 49)]; exact mod))

theorem period49 (r : ℕ) (h : ¬21 ∣ r) : ¬ 2^r ≡ 1 [MOD 49] := by
  have f : ∀ i : Fin 21, i.val ≠ 0 → ¬ 2^i.val ≡ 1 [MOD 49] := by decide +kernel
  have e : 2^r ≡ 2^(r%21) [MOD 49] := by
    conv_lhs => rw [← Nat.mod_add_div r 21,pow_add,pow_mul]
    exact (Nat.ModEq.mul_left _ ((by decide : 2^21 ≡ 1 [MOD 49]).pow (r/21))).trans
      (by rw [one_pow,mul_one])
  intro g
  exact f ⟨_,Nat.mod_lt _ (by decide : 0 < 21)⟩ (by change r%21≠0; omega) (e.symm.trans g)

theorem lift7 (ha : 265 ≤ a) (i : ℕ) (hr : 0 < r) :
    padicValNat 7 (path a (i+r)-path a i) ≤ padicValNat 7 (path a i) + r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have l := path_inc ha (show i < i+r by omega)
    have h := (path_big ha i).1
    by_cases q : 21 ∣ r
    · obtain ⟨s,e⟩ : ∃ s, r=s*7 := ⟨r/7,by omega⟩
      have g := ih s (by omega) (by omega)
      obtain ⟨c,f,b⟩ := stride ha (show 0 < s by omega) i 7
      have mod : c%49=7 := (show _%49=_%49 from b).trans (series_mod s (by omega))
      have z := path_inc ha (show i < i+s by omega)
      rw [e,f,padicValNat.mul (by omega) (by omega),val_one (c:=c) (by decide) mod]
      omega
    obtain ⟨c,f,u,_,_⟩ := path_factor ha i r
    have big : 1 < c := by
      rw [f] at l
      by_contra! h
      have := Nat.mul_le_mul_left (path a i) h
      omega
    have nod : ¬7^2 ∣ c-1 := fun d => period49 r q
      (u.symm.trans ((Nat.modEq_iff_dvd' big.le).mpr d).symm)
    rw [padicValNat_dvd_iff_le (by omega : c-1≠0)] at nod
    rw [f,show path a i*c-path a i=path a i*(c-1) by rw [Nat.mul_sub,mul_one],
      padicValNat.mul (by omega) (by omega)]
    omega

end ThreeFours.NinetyOne.Geo
