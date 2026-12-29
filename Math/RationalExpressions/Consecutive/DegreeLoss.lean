import Math.RationalExpressions.Consecutive.CoefficientBudget
import Math.RationalExpressions.Consecutive.RawFraction

/-! A large constant numerator over a monic polynomial forces a large leading
coefficient in every equivalent representation. Scaling the input turns
that coefficient into a bound on the number of degrees that must disappear. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive
open Polynomial
variable {B L n m a b c d i j : ℕ} {p q r s : ℚ[X]}

private def Scaled (B L n a : ℕ) (p : ℚ[X]) : Prop :=
  ∃ i, Budget 0 (p.comp (C (L : ℚ) * X)) i ∧ 2*i ≤ 4^n * B^a

private theorem product_bound (hi : 2*i ≤ 4^n * B^a) (hj : 2*j ≤ 4^m * B^b) :
    4*(i*j) ≤ 4^(n+m) * B^(a+b) := by
  rw [pow_add,pow_add]
  convert Nat.mul_le_mul hi hj using 1 <;> ring

private theorem Scaled.mul (hp : Scaled B L n a p) (hq : Scaled B L m b q) :
    Scaled B L (n+m) (a+b) (p*q) := by
  obtain ⟨i,hi,bi⟩ := hp
  obtain ⟨j,hj,bj⟩ := hq
  unfold Scaled
  rw [mul_comp]
  exact ⟨_,hi.mul hj,le_trans (by omega) (product_bound bi bj)⟩

private theorem Scaled.cross (hB : 0 < B) (hp : Scaled B L n a p) (hq : Scaled B L m b q)
    (hr : Scaled B L m c r) (hs : Scaled B L n d s) :
    Scaled B L (n+m) (max (a+b) (c+d)) (p*q+r*s) ∧
    Scaled B L (n+m) (max (a+b) (c+d)) (p*q-r*s) := by
  obtain ⟨i,hi,bi⟩ := hp
  obtain ⟨j,hj,bj⟩ := hq
  obtain ⟨u,hu,bu⟩ := hr
  obtain ⟨v,hv,bv⟩ := hs
  have h₁ := (product_bound bi bj).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (le_max_left (a+b) (c+d))))
  have h₂ := (product_bound bu bv).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (le_max_right (a+b) (c+d))))
  rw [add_comm m n] at h₂
  unfold Scaled
  rw [add_comp,sub_comp,mul_comp,mul_comp]
  exact ⟨⟨_,(hi.mul hj).add (hu.mul hv),by omega⟩,
         ⟨_,(hi.mul hj).sub (hu.mul hv),by omega⟩⟩

private theorem Tree.scaled {e : Tree} (hB : 0 < B) (hL : L ≤ B)
    (he : ∀ i ∈ e.labels, i ≤ B) :
    Scaled B L e.labels.length e.raw.a e.raw.num ∧
    Scaled B L e.labels.length e.raw.b e.raw.den := by
  induction e with
  | lit i =>
    have hi := he i (by simp [labels])
    have hX : Budget 0 (X : ℚ[X]) 1 := by simpa using (Budget.centered (m := 0))
    have hC (u : ℕ) : Budget 0 (C (u : ℚ)) u := by simpa using (Budget.const (m := 0) u)
    simp only [Scaled,labels,List.length_cons,List.length_nil,raw,add_comp,X_comp,C_comp,
      one_comp,pow_zero,pow_one,mul_one]
    exact ⟨⟨_,((hC L).mul hX).add (hC i),by omega⟩,
      ⟨1,by simpa using hC 1,by decide⟩⟩
  | bin op l r ih jh =>
    obtain ⟨pl,ql⟩ := ih (fun i hi => he i (List.mem_append_left _ hi))
    obtain ⟨pr,qr⟩ := jh (fun i hi => he i (List.mem_append_right _ hi))
    rw [labels,List.length_append,raw]
    cases op with
    | add => exact ⟨(Scaled.cross hB pl qr pr ql).1,ql.mul qr⟩
    | sub => exact ⟨(Scaled.cross hB pl qr pr ql).2,ql.mul qr⟩
    | mul => exact ⟨pl.mul pr,ql.mul qr⟩
    | div => exact ⟨pl.mul qr,ql.mul pr⟩

private theorem Scaled.leading (hp : Scaled B L n a p) :
    ∃ z : ℤ, p.leadingCoeff * (L : ℚ)^p.natDegree = z ∧ z.natAbs ≤ 4^n * B^a := by
  obtain ⟨i,hi,bi⟩ := hp
  obtain ⟨z,hz,bz⟩ := hi.coeff p.natDegree
  rw [comp_C_mul_X_coeff] at hz
  exact ⟨z,hz,by omega⟩

/-- A constant times the reciprocal of a monic polynomial cannot have a
low-degree numerator if the constant is large relative to the label range.
The conclusion allows arbitrary extra common factors in the raw pair. -/
theorem Tree.constant_numerator_bound {e : Tree} {D : ℚ[X]} {A : ℕ}
    (hB : 0 < B) (he : ∀ i ∈ e.labels, i ≤ B)
    (hd : e.raw.den ≠ 0) (hm : D.Monic)
    (hc : e.raw.num * D = C (A : ℚ) * e.raw.den) :
    A * B^e.raw.num.natDegree ≤ 4^e.labels.length * B^e.raw.a := by
  obtain ⟨z,hz,bz⟩ := (scaled hB (le_refl B) he).1.leading
  obtain ⟨w,hw,_⟩ := (scaled hB (show 1 ≤ B by omega) he).2.leading
  rw [Nat.cast_one,one_pow,mul_one] at hw
  have hw0 : w ≠ 0 := by
    intro hn
    exact (leadingCoeff_ne_zero.mpr hd) (by simp [hw,hn])
  have hl := congrArg leadingCoeff hc
  rw [leadingCoeff_mul,hm.leadingCoeff,mul_one,leadingCoeff_mul,leadingCoeff_C,hw] at hl
  rw [hl] at hz
  have hz' : ((A : ℤ) * w) * (B : ℤ)^e.raw.num.natDegree = z := by exact_mod_cast hz
  rw [← hz',Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
      Int.natAbs_natCast] at bz
  exact le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hw0))) bz

end RationalExpressions.Consecutive
