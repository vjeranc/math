import Math.RationalExpressions.Consecutive.Stabilization

/-! Regularity is a property of the rational function. The original expression
may have failed at this input. A regular nonzero value and a child with known
zero behavior allow us to solve for a regular value of the other child. -/
set_option autoImplicit false
namespace RationalExpressions.Consecutive.Fraction
open Polynomial
variable {x : ℕ} {a b f : Fraction} {v w : ℚ} {op : Op}

/-- Some representative of this quotient is defined with value v at x. -/
def Regular (f : Fraction) (x : ℕ) (v : ℚ) : Prop :=
  f.den ≠ 0 ∧ ∃ N D : ℚ[X], D.eval (x : ℚ) ≠ 0 ∧ N.eval (x : ℚ) = v * D.eval (x : ℚ) ∧
    f.num * D = N * f.den

theorem Regular.eval_eq (h : f.Regular x v) :
    f.num.eval (x : ℚ) = v * f.den.eval (x : ℚ) := by
  obtain ⟨_,N,D,hD,hn,eq⟩ := h
  have he := congrArg (eval (x : ℚ)) eq
  rw [eval_mul, eval_mul, hn] at he
  apply mul_right_cancel₀ hD
  rw [he]
  ring

theorem Regular.num_ne (h : f.Regular x v) (hv : v ≠ 0) : f.num ≠ 0 := by
  obtain ⟨hd,N,D,hD,hn,eq⟩ := h
  intro hz
  have hN : N = 0 := (mul_eq_zero.mp (by simpa [hz] using eq.symm : N * f.den = 0)).resolve_right hd
  rw [hN, eval_zero] at hn
  exact mul_ne_zero hv hD hn.symm

/-- A defined input at which a zero can only come from the zero polynomial. -/
def StableAt (f : Fraction) (x : ℕ) : Prop :=
  f.den.eval (x : ℚ) ≠ 0 ∧ (f.num.eval (x : ℚ) = 0 → f.num = 0)

theorem stableAt_of_value (h : f.atInput x = some v) (hz : v = 0 → f.num = 0) :
    f.StableAt x := by
  unfold atInput at h
  split_ifs at h with hd
  refine ⟨hd, fun he => hz ?_⟩
  rw [← Option.some.inj h, he, zero_div]

private theorem StableAt.obtain (h : f.StableAt x) :
    ∃ v, f.Regular x v ∧ f.num.eval (x : ℚ) = v * f.den.eval (x : ℚ) ∧ (v = 0 → f.num = 0) := by
  let v := f.num.eval (x : ℚ) / f.den.eval (x : ℚ)
  have he : f.num.eval (x : ℚ) = v * f.den.eval (x : ℚ) := (div_mul_cancel₀ _ h.1).symm
  have hd : f.den ≠ 0 := fun hz => h.1 (by simp [hz])
  exact ⟨v, ⟨hd, _, _, h.1, he, rfl⟩, he, fun hv => h.2 (by rw [he,hv,zero_mul])⟩

theorem den_children (h : (a.combine b op).den ≠ 0) : a.den ≠ 0 ∧ b.den ≠ 0 := by
  cases op <;> simp [combine] at h <;> tauto

/-- Solve one step backwards. Multiplication and division can be inverted
because the known child cannot vanish accidentally. -/
theorem Regular.split (h : (a.combine b op).Regular x w)
    (hw : w ≠ 0 ∨ op = .add ∨ op = .sub)
    (hs : a.StableAt x ∨ b.StableAt x) :
    ∃ u v, a.Regular x u ∧ b.Regular x v ∧ op.apply u v = some w := by
  obtain ⟨ha,hb⟩ := den_children h.1
  have hn := h.num_ne
  obtain ⟨hd,N,D,hD,hN,eq⟩ := h
  rcases hs with hs | hs
  · obtain ⟨u,hu,heu,hzu⟩ := hs.obtain
    cases op <;> simp only [combine] at eq hn hd <;> simp at hw
    · refine ⟨u,w-u,hu,⟨hb,N*a.den-a.num*D,a.den*D,?_,?_,?_⟩,?_⟩
      · rw [eval_mul]; exact mul_ne_zero hs.1 hD
      · simp only [eval_sub,eval_mul,hN,heu]; ring
      · linear_combination eq
      · simp [Op.apply]
    · refine ⟨u,u-w,hu,⟨hb,a.num*D-N*a.den,a.den*D,?_,?_,?_⟩,?_⟩
      · rw [eval_mul]; exact mul_ne_zero hs.1 hD
      · simp only [eval_sub,eval_mul,hN,heu]; ring
      · linear_combination -eq
      · simp [Op.apply]
    · have h0 : u ≠ 0 := fun hz => hn hw (by rw [hzu hz,zero_mul])
      refine ⟨u,w/u,hu,⟨hb,N*a.den,a.num*D,?_,?_,?_⟩,?_⟩
      · rw [eval_mul,heu]; exact mul_ne_zero (mul_ne_zero h0 hs.1) hD
      · simp only [eval_mul,hN,heu]; field_simp
      · linear_combination eq
      · simp [Op.apply]; field_simp
    · have h0 : u ≠ 0 := fun hz => hn hw (by rw [hzu hz,zero_mul,zero_mul])
      refine ⟨u,u/w,hu,⟨hb,a.num*D,N*a.den,?_,?_,?_⟩,?_⟩
      · rw [eval_mul,hN]; exact mul_ne_zero (mul_ne_zero hw hD) hs.1
      · simp only [eval_mul,hN,heu]; field_simp
      · apply mul_right_cancel₀ hb
        linear_combination -eq
      · simp [Op.apply, div_ne_zero h0 hw, h0]
  · obtain ⟨v,hv,hev,hzv⟩ := hs.obtain
    cases op <;> simp only [combine] at eq hn hd <;> simp at hw
    · refine ⟨w-v,v,⟨ha,N*b.den-b.num*D,b.den*D,?_,?_,?_⟩,hv,?_⟩
      · rw [eval_mul]; exact mul_ne_zero hs.1 hD
      · simp only [eval_sub,eval_mul,hN,hev]; ring
      · linear_combination eq
      · simp [Op.apply]
    · refine ⟨w+v,v,⟨ha,N*b.den+b.num*D,b.den*D,?_,?_,?_⟩,hv,?_⟩
      · rw [eval_mul]; exact mul_ne_zero hs.1 hD
      · simp only [eval_add,eval_mul,hN,hev]; ring
      · linear_combination eq
      · simp [Op.apply]
    · have h0 : v ≠ 0 := fun hz => hn hw (by rw [hzv hz,mul_zero])
      refine ⟨w/v,v,⟨ha,N*b.den,b.num*D,?_,?_,?_⟩,hv,?_⟩
      · rw [eval_mul,hev]; exact mul_ne_zero (mul_ne_zero h0 hs.1) hD
      · simp only [eval_mul,hN,hev]; field_simp
      · linear_combination eq
      · simp [Op.apply, h0]
    · have h0 : v ≠ 0 := fun hz => hd (by rw [hzv hz,mul_zero,zero_mul])
      refine ⟨w*v,v,⟨ha,N*b.num,b.den*D,?_,?_,?_⟩,hv,?_⟩
      · rw [eval_mul]; exact mul_ne_zero hs.1 hD
      · simp only [eval_mul,hN,hev]; ring
      · apply mul_right_cancel₀ hb
        linear_combination eq
      · simp [Op.apply, h0]

end RationalExpressions.Consecutive.Fraction
