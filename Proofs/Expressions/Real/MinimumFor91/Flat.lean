import Proofs.Expressions.Real.MinimumFor91.Power

namespace ThreeFours.NinetyOne.Flat
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
open Residues
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
open Cancel (hop hop_iter)
def ps : List ℕ := [2, 7, 11, 31, 131]
def atlas : Chart := ⟨ps,eval% edges ps,eval% targets91 ps,eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : Valid atlas := by decide +kernel
abbrev M := atlas.M
abbrev V := ZMod M
abbrev mag := atlas.mag
abbrev ts := atlas.ts

def Normal (c : ℕ) : Prop :=
  (c=1 ∨ (c:ZMod 11)=0) ∧ (c:ZMod 7)^3=1 ∧ (c:ZMod 31)^5=1 ∧ (c:ZMod 131)^5=1

theorem advance {t : ℕ} (ht : 265 ≤ t) (div : M ∣ t) :
    ∃ c : ℕ, hop t = t*c ∧ (c:ZMod 11)=0 ∧ (c:ZMod 7)^3=1 ∧ (c:ZMod 31)^5=1 ∧ (c:ZMod 131)^5=1 := by
  obtain ⟨c,h,_,v⟩ := Cancel.multiplier ht (dvd_trans (by decide : 2 ∣ M) div)
  refine ⟨c,h,?_⟩
  have get (q : ℕ) (hq : 0 < q) (d : 2*q ∣ M) := v q hq (dvd_trans d div)
  rw [get 11 (by decide) (by decide),get 7 (by decide) (by decide),get 31 (by decide) (by decide),
    get 131 (by decide) (by decide)]
  decide +kernel

theorem factor {t : ℕ} (ht : 265 ≤ t) (dv : M ∣ t) (k : ℕ) :
    ∃ c : ℕ, (hop^[k]) t = t*c ∧ Normal c := by
  induction k with
  | zero => exact ⟨1,by simp,by simp [Normal]⟩
  | succ k ih =>
    obtain ⟨c,e,_,a,b,d⟩ := ih
    have big := (hop_iter ht (dvd_trans (by decide : 2 ∣ M) dv) k).1
    obtain ⟨u,f,g,h,i,j⟩ := advance big (by rw [e]; exact dvd_mul_of_dvd_left dv _)
    refine ⟨c*u,?_,?_⟩
    · rw [Function.iterate_succ_apply',f,e,mul_assoc]
    · simp [Normal,Nat.cast_mul,g,mul_pow,a,b,d,h,i,j]

private theorem compare {a i j : ℕ} (ha : 265 ≤ a) (le : i ≤ j) :
    ∃ c : ℕ, (hop^[j]) a.factorial = (hop^[i]) a.factorial * c ∧ Normal c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have n : 265 ≤ a.factorial := ha.trans (Nat.self_le_factorial _)
  have dvd := dvd_trans (by decide +kernel : M ∣ (265:ℕ).factorial) (Nat.factorial_dvd_factorial ha)
  obtain ⟨c,e,_⟩ := factor n dvd i
  rw [add_comm,Function.iterate_add_apply]
  exact factor (hop_iter n (dvd_trans (by decide : 2 ∣ M) dvd) i).1
    (by rw [e]; exact dvd_mul_of_dvd_left dvd _) _



private theorem test : ∀ t ∈ ts, (t:ZMod 7)=0 ∧ (t:ZMod 11) ≠ 0 ∧
    ∀ y ∈ mag, y%31 ≠ 0 → (y:V) ≠ t ∧ (t:V)*y ≠ 1 ∧
      ((y:ZMod 7)=0 → (y:ZMod 11)=0 → (y:ZMod 31)^5=(t:ZMod 31)^5 →
      (y:ZMod 131)^5=(t:ZMod 131)^5 → False) := by decide +kernel

theorem bad {Y : ℚ} {k c : ℕ} (w : Digit Y) (l : p Y=0) (f : Normal c)
    (e : Y=T k*c ∨ (c:ℚ)=T k*Y ∨ T k=c*Y ∨ 1=T k*(c*Y)) : False := by
  obtain ⟨y,my,hy⟩ : ∃ y ∈ mag, Rep Y (y:V) := by simpa only [abs_of_pos w.1] using ok.1.digit w.2
  obtain ⟨t,mt,ht⟩ := ok.hit k
  change Rep (T k) (t:V) at ht
  have n : y%31 ≠ 0 := by
    intro z
    have r := hy.project (by decide : 31 ∣ M)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero z)] at r
    have := Growth.high ⟨w.1.le,w.2⟩ w.1 r; omega
  obtain ⟨a,b,u⟩ := test t mt
  obtain ⟨g,h,r⟩ := u y my n
  have one : Rep 1 (1:V) := by simpa using Rep.nat (M:=M) 1
  obtain ⟨z|z,v,d,p⟩ := f
  · rw [z,Nat.cast_one,mul_one,one_mul] at e
    rcases e with e|e|e|e
    · rw [e] at hy; exact g (hy.unique ht)
    · rw [e] at one; exact h ((ht.mul hy).unique one)
    · rw [e] at ht; exact g (hy.unique ht)
    rw [e] at one; exact h ((ht.mul hy).unique one)
  rcases e with e|e|e|e
  · rw [e] at hy
    have q (m : ℕ) (d : m ∣ M) : (y:ZMod m) = t*c :=
      (hy.project d).unique ((ht.project d).mul (Rep.nat c))
    apply r
    · rw [q 7 (by decide),a,zero_mul]
    · rw [q 11 (by decide),z,mul_zero]
    · rw [q 31 (by decide),mul_pow,d,mul_one]
    rw [q 131 (by decide),mul_pow,p,mul_one]
  · have l := (ht.project (by decide : 7 ∣ M)).mul (hy.project (by decide))
    rw [← e] at l
    have r := (Rep.nat _).unique l
    rw [r,a,zero_mul] at v
    revert v; decide
  · rw [e] at ht
    have q := (ht.project (by decide : 11 ∣ M)).unique
      ((Rep.nat c).mul (hy.project (by decide)))
    rw [q,z,zero_mul] at b; exact b rfl
  · rw [e] at one
    have q := (one.reduce (by decide : 11 ∣ M)).unique
      ((ht.project (by decide)).mul ((Rep.nat c).mul (hy.project (by decide))))
    rw [map_one,z,zero_mul,mul_zero] at q
    exact (by decide : (1:ZMod 11) ≠ 0) q

open Geo
theorem excludes {X Y Z : ℚ} (x : Digit X) (y : Digit Y) (z : Digit Z)
    (hz : 0 < p Z) (px : p X=p Z) (py : p Y=0)
    (e : Linked (X*Y) Z ∨ Linked (X/Y) Z) : False := by
  obtain ⟨a,i,j,ha,r,s⟩ := HSet.same_orbit ⟨x.1.le,x.2⟩ ⟨z.1.le,z.2⟩ hz px
  rcases le_total i j with u|u
  · obtain ⟨c,f,g⟩ := compare ha u
    have F : Z=X*c := by rw [r,s,f,Nat.cast_mul]
    rw [F] at e
    rcases e with ⟨k,e|e⟩|⟨k,e|e⟩
    · exact bad (k:=k) y py g (.inl (mul_left_cancel₀ x.1.ne' (by linear_combination e)))
    · exact bad (k:=k) y py g (.inr (.inl (mul_left_cancel₀ x.1.ne' (by linear_combination e))))
    · rw [div_eq_iff y.1.ne'] at e
      exact bad (k:=k) y py g (.inr (.inr (.inr (mul_left_cancel₀ x.1.ne' (by linear_combination e)))))
    · rw [← mul_div_assoc,eq_div_iff y.1.ne'] at e
      exact bad (k:=k) y py g (.inr (.inr (.inl (mul_left_cancel₀ x.1.ne' (by linear_combination -e)))))
  · obtain ⟨c,f,g⟩ := compare ha u
    have F : X=Z*c := by rw [r,s,f,Nat.cast_mul]
    rw [F] at e
    rcases e with ⟨k,e|e⟩|⟨k,e|e⟩
    · exact bad (k:=k) y py g (.inr (.inr (.inl (mul_left_cancel₀ z.1.ne' (by linear_combination -e)))))
    · exact bad (k:=k) y py g (.inr (.inr (.inr (mul_left_cancel₀ z.1.ne' (by linear_combination e)))))
    · rw [div_eq_iff y.1.ne'] at e
      exact bad (k:=k) y py g (.inr (.inl (mul_left_cancel₀ z.1.ne' (by linear_combination e))))
    · rw [← mul_div_assoc,eq_div_iff y.1.ne'] at e
      exact bad (k:=k) y py g (.inl (mul_left_cancel₀ z.1.ne' (by linear_combination e)))

end ThreeFours.NinetyOne.Flat
