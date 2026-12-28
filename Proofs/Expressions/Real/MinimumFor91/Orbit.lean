import Math.Shared.FiniteChecks
import Proofs.Expressions.Real.MinimumFor91.LowDiv

namespace ThreeFours.NinetyOne.Orbit
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
open Residues
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
open Cancel (hop hop_iter)
def ps : List ℕ := [2, 11, 19, 31, 127, 131]
def c : Chart := ⟨ps,eval% edges ps,eval% targets91 ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : Valid c := by decide +kernel
abbrev M := c.M
abbrev V := ZMod M
abbrev mag := c.mag
abbrev ts := c.ts

def zs := eval% c.mag.filter (fun z => z%31 != 0)
def invs (l : List ℕ) : List ℕ := (l.filter (fun z => z.gcd M == 1)).map fun z => Depth.frac ps 1 z
def ti : List ℕ := eval% invs ts
def zi : List ℕ := eval% invs zs

theorem digit {x : ℚ} (w : Table.Digit x) : ∃ t ∈ mag, Rep x (t:V) := by
  simpa only [abs_of_nonneg w.1] using ok.1.digit w.2

private theorem targetInverses : ∀ t ∈ ts, ∃ i ∈ ti, (t:V)*i = 1 := by decide +kernel
private theorem inverses : ∀ t ∈ zs, Nat.Coprime t M → ∃ i ∈ zi, (t:V)*i = 1 := by decide +kernel
private theorem included : ∀ t ∈ mag, t%31 ≠ 0 → t ∈ zs := by decide +kernel

theorem low {Z : ℚ} (w : Digit Z) (l : p Z ≤ 0) : ∃ z ∈ zs, Rep Z (z:V) := by
  obtain ⟨z,m,hz⟩ := digit ⟨w.1.le,w.2⟩
  refine ⟨z,included _ m ?_,hz⟩
  intro f
  have g := hz.project (by decide : 31 ∣ M)
  rw [(ZMod.natCast_eq_zero_iff z 31).mpr (Nat.dvd_of_mod_eq_zero f)] at g
  exact l.not_gt (Growth.high ⟨w.1.le,w.2⟩ w.1 g)

-- The ring representative is unique for each rational with admissible denominator.
theorem stretch {Z U : ℚ} (w : Digit Z) (l : p Z ≤ 0) (e : Stretch Z U) :
    ∃ t ∈ ts ++ ti, ∃ z ∈ zs, ∃ s : ℕ, Rep U ((t:V)*(z:V)^(2^s:ℕ)) := by
  obtain ⟨z,mz,hz⟩ := low w l
  obtain ⟨k,s,f⟩ := e
  obtain ⟨t,mt,rt⟩ := ok.hit k
  change Rep (T k) (t:V) at rt
  rcases f with f|f
  · exact ⟨t,List.mem_append_left _ mt,z,mz,s,f.symm ▸ rt.mul (hz.pow _)⟩
  obtain ⟨i,mi,v⟩ := targetInverses _ mt
  have inv : Rep (T k)⁻¹ (i:V) := by
    refine ⟨1,↑(91^(2^k:ℕ):ℕ),by positivity,?_,?_,?_⟩
    · push_cast
      have h := rt.unique (by simpa [T] using Rep.nat (M:=M) (91^(2^k:ℕ)))
      rw [show (91:V)^(2^k:ℕ) = t by simpa using h.symm]
      exact isUnit_of_mul_isUnit_left (y := (i:V)) (by rw [v]; exact isUnit_one)
    · push_cast
      exact inv_mul_cancel₀ (Tpos k).ne'
    · have h := rt.unique (by simpa [T] using Rep.nat (M:=M) (91^(2^k:ℕ)))
      push_cast at h ⊢
      rw [← h,mul_comm,v]
  refine ⟨i,List.mem_append_right _ mi,z,mz,s,?_⟩
  rw [show U=(T k)⁻¹*Z^(2^s:ℕ) by rw [f,inv_mul_cancel_left₀ (Tpos k).ne']]
  exact inv.mul (hz.pow _)

def Normal (c : ℕ) : Prop :=
  (c=1 ∨ (c:ZMod 11)=0) ∧ (c:ZMod 19)^18=1 ∧ (c:ZMod 31)^5=1 ∧ (c:ZMod 127)^7=1 ∧ (c:ZMod 131)^5=1

theorem advance {t : ℕ} (ht : 265 ≤ t) (div : M ∣ t) :
    ∃ c : ℕ, hop t = t*c ∧ (c:ZMod 11)=0 ∧ (c:ZMod 19)^18=1 ∧ (c:ZMod 31)^5=1 ∧ (c:ZMod 127)^7=1 ∧ (c:ZMod 131)^5=1 := by
  obtain ⟨c,h,_,v⟩ := Cancel.multiplier ht (dvd_trans (by decide : 2 ∣ M) div)
  refine ⟨c,h,?_⟩
  have get (q : ℕ) (hq : 0 < q) (d : 2*q ∣ M) := v q hq (dvd_trans d div)
  rw [get 11 (by decide) (by decide),get 19 (by decide) (by decide),
    get 31 (by decide) (by decide),get 127 (by decide) (by decide),
    get 131 (by decide) (by decide)]
  decide +kernel

theorem factor {t : ℕ} (ht : 265 ≤ t) (dv : M ∣ t) (k : ℕ) :
    ∃ c : ℕ, (hop^[k]) t = t*c ∧ Normal c := by
  induction k with
  | zero => exact ⟨1,by simp,by simp [Normal]⟩
  | succ k ih =>
    obtain ⟨c,e,_,a,b,d,e1⟩ := ih
    have big := (hop_iter ht (dvd_trans (by decide : 2 ∣ M) dv) k).1
    obtain ⟨u,f,g,h,i,j,k1⟩ := advance big (by rw [e]; exact dvd_mul_of_dvd_left dv _)
    refine ⟨c*u,?_,?_⟩
    · rw [Function.iterate_succ_apply',f,e,mul_assoc]
    · simp [Normal,Nat.cast_mul,g,mul_pow,a,b,d,e1,h,i,j,k1]

private def f11 := ZMod.castHom (by decide : 11 ∣ M) (ZMod 11)
private def f19 := ZMod.castHom (by decide : 19 ∣ M) (ZMod 19)
private def f31 := ZMod.castHom (by decide : 31 ∣ M) (ZMod 31)
private def f127 := ZMod.castHom (by decide : 127 ∣ M) (ZMod 127)
private def f131 := ZMod.castHom (by decide : 131 ∣ M) (ZMod 131)

private def Pass (b : V) : Prop :=
  b ≠ 1 ∧ (f11 b = 0 → f31 b ^ 5 = 1 → f131 b ^ 5 = 1 → f127 b ^ 7 = 1 → f19 b ^ 18 = 1 → False)

private instance : DecidablePred Pass := fun b => by unfold Pass; infer_instance

private def Check (t : ℕ) (u : V) := Pass ((t:V)*u)
private instance (t : ℕ) : DecidablePred (Check t) := fun b => by unfold Check; infer_instance

private theorem check : ∀ t ∈ ts ++ ti, ∀ z ∈ zs, Depth.Fibre (Check t) (z:V) := by
  iterate 2 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

private theorem reject {U : ℚ} {b : V} {c : ℕ} (h : Pass b) (hb : Rep U b)
    (nc : Normal c) (eq : U = c ∨ U*c = 1) : False := by
  obtain ⟨one|zero,u,v,v1,v2⟩ := nc
  · have e : U = 1 := by simpa [one] using eq
    rw [e] at hb
    exact h.1 (hb.unique (by simpa using (Rep.nat (M:=M) 1)))
  rcases eq with e|e
  · rw [e] at hb
    have f := hb.unique (Rep.nat _)
    apply h.2
    · rw [f,map_natCast,zero]
    all_goals rwa [f,map_natCast]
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



theorem excludes {X Y Z : ℚ} (w : Digit Z) (l : p Z ≤ 0) (hx : Digit X) (hy : Digit Y)
    (e : Stretch Z (X/Y)) : False := by
  have py := Low.Division.large w l hx hy e
  obtain ⟨t,mt,z,mz,s,rv⟩ := stretch w l e
  have hv : Pass ((t:V)*(z:V)^(2^s:ℕ)) := (check _ mt _ mz).all s
  have pe : p X = p Y := by
    obtain ⟨k,r,h⟩ := e
    have a : p (T k) = 0 := by
      unfold p T
      rw [padicValRat.pow,show padicValRat 199 (91:ℚ) = 0 by decide +kernel,mul_zero]
    have b : p (Z^(2^r:ℕ)) = 0 := by
      have u := le_antisymm l (level w.2).nonneg.1
      unfold p at *
      rw [padicValRat.pow,u,mul_zero]
    rcases h with h|h
    · have eq := congrArg p h
      unfold p at *
      rw [padicValRat.div hx.1.ne' hy.1.ne',padicValRat.mul (Tpos _).ne' (pow_pos w.1 _).ne',a,b] at eq
      omega
    · have eq := congrArg p h
      unfold p at *
      rw [b,padicValRat.mul (Tpos _).ne' (div_pos hx.1 hy.1).ne',a,padicValRat.div hx.1.ne' hy.1.ne'] at eq
      omega
  obtain ⟨a,i,j,ha,ex,ey⟩ := HSet.same_orbit ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ py pe
  rcases le_total j i with u|u
  · obtain ⟨c,f,g⟩ := compare ha u
    have F : X = Y*c := by rw [ex,ey,f,Nat.cast_mul]
    exact reject hv rv g (.inl (by rw [F,mul_div_cancel_left₀ _ hy.1.ne']))
  · obtain ⟨c,f,g⟩ := compare ha u
    have F : Y = X*c := by rw [ex,ey,f,Nat.cast_mul]
    exact reject hv rv g (.inr (by rw [div_mul_eq_mul_div,← F,div_self hy.1.ne']))

end ThreeFours.NinetyOne.Orbit
