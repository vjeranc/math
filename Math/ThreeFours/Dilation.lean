import Math.ThreeFours.TwoDigit

/-! Dilation through any number of roots for both rational point sets. -/
namespace ThreeFours
open QDomain
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {x y : ℝ} {a b : ℚ} {n k : ℕ}

namespace TwoDigit
variable {P : ℚ → Prop}

private theorem rational_factor (keep : Admits P) (sc : Schanuel) (hx : Atom a) (hy : Surface P (b:ℝ))
    (f : Factor a b ((n:ℝ)^(2^k:ℕ))) : Split P n := by
  refine .inl ⟨a,b,hx,hy.shadow keep sc,.inr ?_⟩
  have lift {u : ℚ} (e : (n:ℝ)^(2^k:ℕ) = (u:ℝ)) : Outer n u :=
    ⟨k,by rw [show u=(n:ℚ)^(2^k:ℕ) by exact_mod_cast e.symm,abs_of_nonneg (by positivity)]⟩
  rcases f with f|f|f
  · exact .inl (lift (by rwa [Rat.cast_mul]))
  · exact .inr (.inl (lift (by rwa [Rat.cast_div])))
  · exact .inr (.inr (lift (by rwa [Rat.cast_div])))

/-- In a multiplicative translate, the rational coordinate of a mixed
product can change sides. The remaining two factors still belong to Surface. -/
theorem dilate (keep : Admits P) (sc : Schanuel) (hn : n ≠ 0) (hx : Writes 1 x) (hy : Surface P y)
    (f : Factor x y ((n:ℝ)^(2^k:ℕ))) : Split P n := by
  obtain ⟨j,w⟩ := hy
  induction j using Nat.strong_induction_on generalizing k x y with
  | h j ih =>
    have nz : (n:ℝ)^(2^k:ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn)
    have r : ∃ q : ℚ, (q:ℝ) = (n:ℝ)^(2^k:ℕ) := ⟨(n:ℚ)^(2^k:ℕ),by simp⟩
    by_cases ix : Irrational x
    · have iy : Irrational y := fun v => ix ((f.rat_iff nz r).mpr v)
      cases j with
      | succ j =>
        rw [pow_succ',pow_mul] at w
        exact ih j (by omega) (k:=k+1) (hx.one_square ix)
          (by rw [pow_succ (2:ℕ) k,pow_mul]; exact f.sq) w
      | zero =>
        simp only [pow_zero,pow_one] at w
        have hd := (f.isolate nz).swap.dyadic hx.one_dyadic r
        have mix {a : ℝ} {b : ℚ} (ha : Writes 1 a) (hb : Atom b) (g : Factor a b y) :
            Split P n := by
          obtain ⟨d,u,v⟩ := f.regroup nz g
          obtain ⟨c,rfl⟩ := (v.rat_iff nz r).mpr ⟨b,rfl⟩
          exact rational_factor keep sc hb (Surface.factor hx ha u) v.swap
        have single (v : Writes 1 y) : Split P n :=
          mix v (b:=1) (by simpa [Atom] using one_digit_one) (.inl (by simp))
        rcases w.dyadic sc iy hd with ⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,g⟩
        · subst y
          by_cases na : a = 0
          · exact single (by simpa [na] using hb)
          by_cases nb : b = 0
          · exact single (by simpa [nb] using ha)
          have ra := ha.one_radical
          have rb := hb.one_radical
          have irr {u v : ℝ} (hu : Radical u) (hv : Radical v) (nu : u ≠ 0)
              (eq : a+b = u+v) : Irrational u := by
            obtain ⟨⟨p,hp⟩,_⟩ := (hu.div hd.radical).rational_sum (hv.div hd.radical)
              (r := 1) one_ne_zero (by rw [← add_div,← eq,div_self iy.ne_zero,Rat.cast_one])
            have np : p ≠ 0 := by
              intro h
              rw [h,Rat.cast_zero] at hp
              exact div_ne_zero nu iy.ne_zero hp.symm
            rw [(div_eq_iff iy.ne_zero).mp hp.symm]
            exact iy.ratCast_mul np
          exact .inr ⟨k,x,a+b,hx,ix,⟨iy,a,b,ha,hb,irr ra rb na rfl,irr rb ra nb (add_comm _ _),
            rfl,ra.ratio_of_sum rb hd.radical iy.ne_zero⟩,f⟩
        exact mix ha hb g
    obtain ⟨b,rfl⟩ := (f.rat_iff nz r).mp (not_not.mp ix)
    obtain ⟨a,rfl⟩ := not_not.mp ix
    exact rational_factor keep sc (a:=a) (b:=b) hx ⟨j,w⟩ f

end TwoDigit

/-- The last split is rational unless a factor cancels an irrational sum. -/
abbrev RationalCases := TwoDigit.Split Pair

theorem A₂.dilate (sc : Schanuel) (hn : n ≠ 0) (hx : Writes 1 x) (hy : A₂ y)
    (f : Factor x y ((n:ℝ)^(2^k:ℕ))) : RationalCases n :=
  TwoDigit.dilate (fun _ h => h.toPair) sc hn hx hy f

theorem NormalForms.dilate (sc : Schanuel) (hn : n ≠ 0) (hx : Writes 1 x)
    (hy : NormalForms.Surface y) (f : Factor x y ((n:ℝ)^(2^k:ℕ))) : NormalForms.Split n :=
  TwoDigit.dilate (fun _ h => h) sc hn hx hy f

end ThreeFours
