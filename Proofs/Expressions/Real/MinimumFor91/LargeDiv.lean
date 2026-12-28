import Proofs.Expressions.Real.MinimumFor91.Residues

namespace ThreeFours.NinetyOne.LargeDiv
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
open Residues
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
open Cancel (hop hop_iter)
def ps : List ℕ := [2, 11, 79, 131]
def atlas : Chart := ⟨ps,eval% edges ps,eval% targets91 ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : Valid atlas := by decide +kernel
abbrev M := atlas.M
abbrev V := ZMod M
abbrev mag := atlas.mag
abbrev ts := atlas.ts

def Normal (c : ℕ) : Prop :=
  (c=1 ∨ (c:ZMod 11)=0) ∧ (c:ZMod 79)^26=1 ∧ (c:ZMod 131)^10=1

theorem advance {t : ℕ} (ht : 265 ≤ t) (div : M ∣ t) :
    ∃ c : ℕ, hop t = t*c ∧ (c:ZMod 11)=0 ∧ (c:ZMod 79)^26=1 ∧ (c:ZMod 131)^10=1 := by
  obtain ⟨c,h,_,v⟩ := Cancel.multiplier ht (dvd_trans (by decide : 2 ∣ M) div)
  refine ⟨c,h,?_⟩
  have get (q : ℕ) (hq : 0 < q) (d : 2*q ∣ M) := v q hq (dvd_trans d div)
  rw [get 11 (by decide) (by decide),get 79 (by decide) (by decide),
    get 131 (by decide) (by decide)]
  decide +kernel

theorem factor {t : ℕ} (ht : 265 ≤ t) (dv : M ∣ t) (k : ℕ) :
    ∃ c : ℕ, (hop^[k]) t = t*c ∧ Normal c := by
  induction k with
  | zero => exact ⟨1,by simp,by simp [Normal]⟩
  | succ k ih =>
    obtain ⟨c,e,_,a,b⟩ := ih
    have big := (hop_iter ht (dvd_trans (by decide : 2 ∣ M) dv) k).1
    obtain ⟨u,f,g,h,i⟩ := advance big (by rw [e]; exact dvd_mul_of_dvd_left dv _)
    refine ⟨c*u,?_,?_⟩
    · rw [Function.iterate_succ_apply',f,e,mul_assoc]
    · simp [Normal,Nat.cast_mul,g,mul_pow,a,b,h,i]

private def f11 := ZMod.castHom (by decide : 11 ∣ M) (ZMod 11)
private def f79 := ZMod.castHom (by decide : 79 ∣ M) (ZMod 79)
private def f131 := ZMod.castHom (by decide : 131 ∣ M) (ZMod 131)

private def Pass (b : V) : Prop :=
  b ≠ 1 ∧ b ≠ -1 ∧ (f11 b = 0 → f79 b ^ 26 = 1 → f131 b ^ 10 = 1 → False) ∧
  (f79 b = 0 → f131 b = 0 → False)

private instance : DecidablePred Pass := fun b => by unfold Pass; infer_instance

private theorem flip {b : V} (h : Pass b) : Pass (-b) := by
  refine ⟨by simpa [neg_eq_iff_eq_neg] using h.2.1,by simpa using h.1,?_,?_⟩
  · simp only [map_neg,neg_eq_zero,(by decide : Even 26).neg_pow,(by decide : Even 10).neg_pow]
    exact h.2.2.1
  · simpa only [map_neg,neg_eq_zero] using h.2.2.2

set_option Elab.async false
private theorem check : ∀ t ∈ ts, ∀ z ∈ mag,
    Depth.Fibre Pass ((t:V)+z) ∧ Depth.Fibre Pass ((t:V)-z) := by decide +kernel

private theorem reject {U : ℚ} {b : V} {c : ℕ} (h : Pass b) (hb : Rep U b)
    (nc : Normal c) (eq : U = c ∨ U*c = 1) : False := by
  obtain ⟨one|zero,u,v⟩ := nc
  · have e : U = 1 := by simpa [one] using eq
    rw [e] at hb
    exact h.1 (hb.unique (by simpa using (Rep.nat (M:=M) 1)))
  rcases eq with e|e
  · rw [e] at hb
    have f := hb.unique (Rep.nat _)
    apply h.2.2.1
    · rw [f,map_natCast,zero]
    · rwa [f,map_natCast]
    · rwa [f,map_natCast]
  · have p := hb.mul (Rep.nat c)
    rw [e] at p
    have f := congrArg f11 (p.unique (by simpa using (Rep.nat (M:=M) 1) : Rep 1 (1:V)))
    rw [map_mul,map_natCast,zero,mul_zero,map_one] at f
    exact (by decide : (0:ZMod 11) ≠ 1) f

private theorem compare {a i j : ℕ} (ha : 265 ≤ a) (le : i ≤ j) :
    ∃ c : ℕ, (hop^[j]) a.factorial = (hop^[i]) a.factorial * c ∧ Normal c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have n : 265 ≤ a.factorial := ha.trans (Nat.self_le_factorial _)
  have dvd := dvd_trans (by decide +kernel : M ∣ (265:ℕ).factorial) (Nat.factorial_dvd_factorial ha)
  obtain ⟨c,e,_⟩ := factor n dvd i
  rw [add_comm,Function.iterate_add_apply]
  exact factor (hop_iter n (dvd_trans (by decide : 2 ∣ M) dvd) i).1
    (by rw [e]; exact dvd_mul_of_dvd_left dvd _) _


private theorem decompose {a x : ℕ} (big : 265 ≤ a) (i : ℕ) (g : a+131 ≤ x) (j : ℕ) :
    ∃ c v : ℕ, (hop^[i]) a.factorial = a.factorial * c ∧ Normal c ∧
      (hop^[j]) x.factorial = a.factorial * (M * v) := by
  have div : M ∣ a.factorial :=
    dvd_trans (by decide +kernel : M ∣ (265:ℕ).factorial) (Nat.factorial_dvd_factorial big)
  obtain ⟨c,f,u⟩ := factor (big.trans (Nat.self_le_factorial _)) div i
  have d : a.factorial*M ∣ x.factorial :=
    dvd_trans (Nat.mul_dvd_mul_left _ (by decide +kernel : M ∣ (131:ℕ).factorial))
      ((Nat.factorial_mul_factorial_dvd_factorial_add a 131).trans (Nat.factorial_dvd_factorial g))
  obtain ⟨w,e,_⟩ := factor ((show 265 ≤ x by omega).trans (Nat.self_le_factorial _))
    (dvd_trans (dvd_mul_left _ a.factorial) d) j
  obtain ⟨v,hv⟩ := d.trans (dvd_of_mul_right_eq _ e.symm)
  exact ⟨c,v,f,u,by rw [hv,mul_assoc]⟩

private theorem unit_rule {u : V} {c : ℕ}
    {q : ℕ} (hq : q ∣ M)
    (hu : ∃ n : ℕ, 0 < n ∧ (c:ZMod q)^n = 1)
    (h : u*c = 0) : ZMod.castHom hq (ZMod q) u = 0 := by
  obtain ⟨n,hn,ne⟩ := hu
  have p := congrArg (ZMod.castHom hq (ZMod q)) h
  rw [map_mul,map_natCast,map_zero] at p
  have d := (isUnit_pow_iff hn.ne').mp (show IsUnit ((c:ZMod q)^n) by rw [ne]; exact isUnit_one)
  exact d.mul_right_cancel (by rw [p,zero_mul])

theorem excludes {k s : ℕ} {Z B X Y : ℚ} (hz : Atom Z) (hb : 0 < B)
    (sg : |B| = |(91:ℚ)^(2^k:ℕ) + Z|) (hx : Table.Digit X) (hy : Table.Digit Y)
    (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y) (py : 0 < p Y) : False := by
  obtain ⟨b,rep,hv⟩ := rectangle ok.1 (ok.hit k) (test:=Pass) (fun _ => flip) check s hz sg
  have rv := rep.pow (2^s:ℕ)
  have nx := (div_pos_iff_of_pos_right ny).mp ((pow_pos hb (2^s:ℕ)).trans_eq e)
  have hb0 : 0 ≤ p B := by
    have nb := abs_ne_zero.mpr hb.ne'
    rw [sg] at nb
    have hn := abs_ne_zero.mp nb
    have lo := (level hz).nonneg
    unfold p at *
    rw [← val_abs _ B,sg,val_abs]
    have v := padicValRat.min_le_padicValRat_add (p:=199) hn
    rw [padicValRat.pow,show padicValRat 199 (91:ℚ) = 0 by decide +kernel,mul_zero] at v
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
      exact reject hv rv g (.inl (by rw [e,F,mul_div_cancel_left₀ _ ny.ne']))
    · obtain ⟨c,f,g⟩ := compare ha u
      have F : Y = X*c := by rw [ex,ey,f,Nat.cast_mul]
      exact reject hv rv g (.inr (by rw [e,div_mul_eq_mul_div,← F,div_self ny.ne']))
  have gap := digit_gap wx wa hx0 l
  obtain ⟨c,v,f,g,h⟩ := decompose ha j (x:=x) (by omega) i
  have id : B^(2^s:ℕ) * c = (↑(M*v:ℕ):ℚ) := by
    apply mul_left_cancel₀ (show (a.factorial:ℚ) ≠ 0 by positivity)
    rw [mul_left_comm,← Nat.cast_mul,← f,← ey,e,div_mul_cancel₀ _ ny.ne',
      ex,h,Nat.cast_mul a.factorial]
  have z := rv.mul (Rep.nat c)
  rw [id] at z
  have eq := z.unique (Rep.nat _)
  rw [Nat.cast_mul,ZMod.natCast_self,zero_mul] at eq
  apply hv.2.2.2
  · exact unit_rule (by decide) ⟨26,by decide,g.2.1⟩ eq
  · exact unit_rule (by decide) ⟨10,by decide,g.2.2⟩ eq

end ThreeFours.NinetyOne.LargeDiv
