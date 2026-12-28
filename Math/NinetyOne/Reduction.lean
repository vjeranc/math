import Math.NinetyOne.Duo

namespace ThreeFours.NinetyOne.Geo
open Nat QDomain Cancel QDomain.Growth
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩
variable {n m k a i j d b : ℕ} {X Y R Z q B : ℚ}

theorem scaled (f : Table.Scale (T k) Z B) (e : R=B^(2^j:ℕ)) :
    Relation (T (k+j)) R (Z^(2^j:ℕ)) := by
  rw [← Tpow,e]
  rcases f with f|f|f
  · exact .inl (by rw [f,mul_pow])
  · exact .inr (.inl (by rw [f,mul_pow]))
  exact .inr (.inr (by rw [f,mul_pow]))

theorem up (z : Digit Z) (hz : 0 < p Z) (hd : 0 < d) (f : Relation (T k) R (Z^d))
    (hr : 0 < R) (pr : 0 ≤ p R) : Linked R (Z^d) :=
  linked (pow_pos z.1 _) (by rw [p_pow]; positivity) hr pr f

theorem flip (f : Relation (T k) R (Z^d)) (hr : 0 < R) :
    Linked R (Z^d) ∨ Linked R⁻¹ (Z^d) := by
  rcases f with f|f
  · exact .inr ⟨k,.inr (by rw [f,mul_comm R,mul_inv_cancel_right₀ hr.ne'])⟩
  exact .inl ⟨k,f⟩

theorem no_mul (x : Digit X) (y : Digit Y) (z : Digit Z) (hz : 0 < p Z)
    (link : Linked (X*Y) (Z^(2^j:ℕ))) : False := by
  rcases le_total (p Y) (p X) with h|h
  · exact pair x y z hz h (.inl link)
  rw [mul_comm X] at link
  exact pair y x z hz h (.inl link)

theorem no_div (x : Digit X) (y : Digit Y) (z : Digit Z) (hz : 0 < p Z)
    (link : Linked (X/Y) (Z^(2^j:ℕ))) : False := by
  have t := link.high (div_pos x.1 y.1) z.1 hz (by positivity)
  rw [p_div x y] at t
  exact pair x y z hz (by omega) (.inr link)

theorem signs (x y : ℚ) : |x+y| = |x|+|y| ∨ |x+y| = abs (|x|-|y|) := by
  rcases abs_choice x with hx|hx <;> rcases abs_choice y with hy|hy <;> rw [hx,hy]
  · have := abs_nonneg x; have := abs_nonneg y
    left; exact abs_of_nonneg (by linarith)
  · exact .inr (by rw [sub_neg_eq_add])
  · exact .inr (by rw [show -x-y = -(x+y) by ring,abs_neg])
  · have := abs_nonneg x; have := abs_nonneg y
    left; rw [← neg_add]; exact abs_of_nonpos (by linarith)

theorem digit_two : Digit 2 := by
  refine ⟨by norm_num,?_⟩
  have r := four.sqrt (by norm_num)
  norm_num [Atom] at r ⊢
  exact r

def Split (R X Y : ℚ) := R = X+Y ∨ R = X-Y
def LastSum : Prop := ∃ (j : ℕ) (X Y R Z : ℚ), Digit X ∧ Digit Y ∧ Y < X ∧ Digit Z ∧
  0 < p Z ∧ 0 < R ∧ Split R X Y ∧ Linked R (Z^(2^j:ℕ))

theorem sort_sum (x : Atom X) (y : Atom Y) (z : Digit Z) (hz : 0 < p Z)
    (hr : 0 < |X+Y|) (f : Relation (T k) |X+Y| (Z^(2^j:ℕ))) : LastSum := by
  have p0 := padicValRat.min_le_padicValRat_add (p:=199) (abs_pos.mp hr)
  have nx := (level x).nonneg.1
  have ny := (level y).nonneg.1
  have g : 0 ≤ p |X+Y| := by
    unfold p at *
    rw [val_abs]
    omega
  have e := up z hz (by positivity) f hr g
  have single {U : ℚ} (w : Atom U) (t : |X+Y|=|U|) : False := by
    have d : Digit |X+Y| := ⟨hr,by rw [t]; exact (magnitude_digit w).2⟩
    exact no_link_power z hz d hr e (by positivity) (u:=1) (v:=1) (by decide) (by simp)
  by_cases a : X=0
  · exact (single y (by rw [a,zero_add])).elim
  by_cases b : Y=0
  · exact (single x (by rw [b,add_zero])).elim
  have dx : Digit |X| := ⟨abs_pos.mpr a,(magnitude_digit x).2⟩
  have dy : Digit |Y| := ⟨abs_pos.mpr b,(magnitude_digit y).2⟩
  have s := signs X Y
  rcases lt_trichotomy |Y| |X| with l|l|l
  · rw [abs_of_pos (sub_pos.mpr l)] at s
    exact ⟨j,_,_,_,_,dx,dy,l,z,hz,hr,s,e⟩
  · rw [l] at s
    rcases s with s|s
    · rw [s,← mul_two] at e
      exact (no_mul dx digit_two z hz e).elim
    rw [s,sub_self,abs_zero] at hr; exact (lt_irrefl _ hr).elim
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr l),add_comm |X|] at s
  exact ⟨j,_,_,_,_,dy,dx,l,z,hz,hr,s,e⟩

theorem last_sum (h : HighProduct) : LastSum := by
  obtain ⟨k,j,Z,B,R,z,hz,hb,g,e,f⟩ := h
  have hr : 0 < |R| := (pow_pos hb _).trans_eq e.symm
  have r := scaled f e
  cases g with
  | lit a =>
    have zero : p |R|=0 := by
      rcases lit_two a with rfl|rfl|rfl|rfl|rfl <;> rw [abs_of_pos (by norm_num)] <;> decide +kernel
    have t := (up z hz (by positivity) r hr zero.ge).high hr z.1 hz (by positivity)
    omega
  | fact m => exact (Unary.fact z hz f (by rw [← e,Nat.abs_cast])).elim
  | der m => exact (Unary.der z hz hb f (by rw [← e,Nat.abs_cast])).elim
  | sum a b => exact sort_sum a b z hz hr r
  | @mul a b wa wb =>
    have ne := mul_ne_zero_iff.mp (abs_pos.mp hr)
    have x : Digit |a| := ⟨abs_pos.mpr ne.1,(magnitude_digit wa).2⟩
    have y : Digit |b| := ⟨abs_pos.mpr ne.2,(magnitude_digit wb).2⟩
    rw [abs_mul] at hr r
    have l := up z hz (by positivity) r hr (by rw [p_mul x y];
                                                exact add_nonneg (level x.2).nonneg.1 (level y.2).nonneg.1)
    exact (no_mul x y z hz l).elim
  | @div a b wa wb nb =>
    have ne := (div_ne_zero_iff.mp (abs_pos.mp hr)).1
    have x : Digit |a| := ⟨abs_pos.mpr ne,(magnitude_digit wa).2⟩
    have y : Digit |b| := ⟨abs_pos.mpr nb,(magnitude_digit wb).2⟩
    rw [abs_div] at hr r
    rcases flip r hr with l|l
    · exact (no_div x y z hz l).elim
    rw [inv_div] at l
    exact (no_div y x z hz l).elim
  | @pow a b u wa _ ha hu eq =>
    rw [abs_of_nonneg hu] at hr r
    rcases flip r hr with l|l
    · exact (no_link_power z hz ⟨ha,wa⟩ hr l (by positivity) b.den_pos eq).elim
    exact (no_link_power z hz ⟨ha,wa⟩ (inv_pos.mpr hr) l (by positivity) b.den_pos
      (v:=-b.num) (by rw [inv_pow,eq,zpow_neg])).elim

end ThreeFours.NinetyOne.Geo

namespace ThreeFours.NinetyOne
theorem sums_only (w : Writes 3 (91:ℝ)) : Geo.LastSum := Geo.last_sum (rational_only w)
end ThreeFours.NinetyOne

#print axioms ThreeFours.NinetyOne.sums_only
