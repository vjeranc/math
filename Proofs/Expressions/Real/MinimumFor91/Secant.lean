import Proofs.Expressions.Real.MinimumFor91.Odd

namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel Checks
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
local notation "D" => numDerangements
variable {n m q k : ℕ}

theorem der_congr (hq : 0 < q) (e : Even q) (h : m ≡ n [MOD q]) : D m ≡ D n [MOD q] := by
  change D m % q = D n % q
  rw [der_period _ _ hq e,der_period _ _ hq e,show m%q=n%q from h]

theorem der_gt (h : m<n) (g : 8 ≤ n) : D m < D n := by
  have b : D m ≤ m.factorial := by
    by_cases hm : 3 ≤ m
    · have := der_bounds hm; omega
    interval_cases m <;> decide
  have t := Nat.factorial_le (show m ≤ n-1 by omega)
  have f : n.factorial = n * (n-1).factorial := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using factorial_succ (n-1)
  have u := der_bounds (show 3 ≤ n by omega)
  have l := Nat.mul_lt_mul_of_pos_right (show 3 < n by omega) (Nat.factorial_pos (n-1))
  omega

theorem slope {u v a b c : ℕ} (h : m<n) (g : v=m*b+c) (f : u=n*a+c)
    (e : u-v=(n-m)*k) (l : v≤u) (d : q ∣ m) (t : 0 < m → b ≡ a [MOD n-m]) :
    k ≡ a [MOD q] := by
  have z : m*b ≡ m*a [MOD (n-m)*q] := by
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · rw [zero_mul,zero_mul]
    rw [mul_comm (n-m)]
    exact ((t hm).mul_left' m).of_dvd (Nat.mul_dvd_mul d (dvd_refl _))
  have r := (z.add_right c).add_right ((n-m)*a)
  have eq : m*a+c+(n-m)*a = u := by
    rw [f,add_right_comm,← add_mul,Nat.add_sub_of_le h.le]
  rw [← g,eq] at r
  apply Nat.ModEq.mul_left_cancel' (by omega : n-m ≠ 0)
  apply (Nat.ModEq.refl v).add_left_cancel
  rw [← e,Nat.add_sub_of_le l]
  exact r.symm

theorem prev (g : 0<n) (e : 0<q) (d : q ∣ n) : (n-1)%q = q-1 := by
  have := Nat.mod_eq_zero_of_dvd d
  by_cases h : q=1
  · simp [h,Nat.mod_one]
  have z := Nat.add_mod (n-1) 1 q
  rw [Nat.sub_add_cancel g,this,Nat.mod_eq_of_lt (by omega : 1 < q)] at z
  have := Nat.mod_lt (n-1) e
  by_contra! ne
  rw [Nat.mod_eq_of_lt (by omega : (n-1)%q+1 < q)] at z
  omega

theorem secant (g : 8 ≤ n) (l : m<n) (en : 2 ∣ n) (em : 2 ∣ m) :
    ∃ c : ℕ, D n-D m=(n-m)*c ∧ 0 < c ∧
      ∀ p : ℕ, 0<p → 2*p ∣ n → 2*p ∣ m → c ≡ derMod (2*p) (2*p-1) [MOD p] := by
  have ev : Even (n-m) := Nat.even_iff.mpr (by omega)
  have h : m ≡ n [MOD n-m] := (Nat.modEq_iff_dvd' l.le).mpr (dvd_refl _)
  have big := der_gt l g
  obtain ⟨c,e⟩ := (Nat.modEq_iff_dvd' big.le).mp (der_congr (by omega) ev h)
  refine ⟨c,e,Nat.pos_of_ne_zero (fun r => by rw [r,mul_zero] at e; omega),?_⟩
  intro p hp a b
  have x := slope l (der_even (show m%2=0 by omega)) (der_even (show n%2=0 by omega))
    e big.le (dvd_trans (dvd_mul_left p 2) b) (fun u =>
      der_congr (by omega) ev (h.sub u (by omega) (Nat.ModEq.refl 1)))
  apply x.trans
  apply Nat.ModEq.of_dvd (dvd_mul_left p 2)
  change D (n-1)%(2*p) = _%(2*p)
  rw [der_period _ _ (by omega) (even_two_mul _),prev (by omega) (by omega) a]
  exact (Nat.mod_mod_of_dvd (D (n-1)) (dvd_refl (2*p)) |>.symm |>
    fun z => by rwa [der_period _ _ (by omega) (even_two_mul _),prev (by omega) (by omega) a] at z)

def Top (n : ℕ) := Digit (n:ℚ) ∧ 0 < p (n:ℚ)

theorem Top.size (x : Top n) : (265:ℕ).factorial ≤ n := by
  obtain ⟨a,i,u⟩ := ray x.1 x.2
  have eq : n = path a i := by exact_mod_cast u.eq
  rw [eq]
  exact (Nat.factorial_le u.base.2).trans (path_le u.base.2 i)

theorem Top.big (x : Top n) : 265 ≤ n := (Nat.self_le_factorial _).trans x.size
theorem Top.write (x : Top n) : Writes 1 n := by simpa [Atom] using x.1.2

theorem Top.dv (x : Top n) (d : q ∣ (265:ℕ).factorial) : q ∣ n := by
  obtain ⟨a,i,u⟩ := ray x.1 x.2
  have eq : n = path a i := by exact_mod_cast u.eq
  rw [eq]
  exact d.trans ((Nat.factorial_dvd_factorial u.base.2).trans (path_dvd u.base.2 _))

theorem Top.vals (x : Top n) (y : m=0 ∨ Top m) (l : m<n) :
    let U : ℚ := (D n:ℚ)-D m
    p U = p ((n:ℚ)-m) ∧ padicValRat 7 U = padicValRat 7 ((n:ℚ)-m) ∧
    G U = G ((n:ℚ)-m) + 1 := by
  have dv {q : ℕ} (d : q ∣ (265:ℕ).factorial) : q ∣ m :=
    y.elim (fun h => h.symm ▸ dvd_zero _) (fun a => a.dv d)
  have g : 8 ≤ n := by have := x.big; omega
  obtain ⟨c,e,h,u⟩ := secant g l (x.dv (by decide)) (dv (by decide))
  have a : padicValNat 2 c=1 := by
    apply val_one (by decide)
    exact (show c%4=derMod 8 7%4 from u 4 (by decide) (x.dv (by decide)) (dv (by decide))).trans
      (by decide)
  have b : padicValNat 11 c=0 := by
    apply padicValNat.eq_zero_of_not_dvd
    rw [(u 11 (by decide) (x.dv (by decide)) (dv (by decide))).dvd_iff (dvd_refl _)]
    decide +kernel
  have f : padicValNat 7 c=0 := by
    apply padicValNat.eq_zero_of_not_dvd
    rw [(u 7 (by decide) (x.dv (by decide)) (dv (by decide))).dvd_iff (dvd_refl _)]
    decide +kernel
  have r : padicValNat 199 c=0 := by
    apply padicValNat.eq_zero_of_not_dvd
    rw [(u 199 (by decide) (x.dv (by decide)) (dv (by decide))).dvd_iff (dvd_refl _)]
    decide +kernel
  dsimp only [p,G]
  rw [← Nat.cast_sub (der_gt l g).le,← Nat.cast_sub l.le,e]
  simp only [padicValRat.of_nat,padicValNat.mul (by omega : n-m ≠ 0) h.ne',a,b,f,r]
  omega

end ThreeFours.NinetyOne.Geo
