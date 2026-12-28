import Proofs.Expressions.Real.ThreeFoursGaps.Result

/-! Use the same explicit multiplier as the original family at the shorter index.
The identification uses only congruences and factorial growth. -/
namespace ThreeFours.SmallerWitness
open Nat Family
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def multiplier : ℕ :=
  79909875249381498926070742771428563363868848213111531404922814493251729327176687641870174472084371701165767070493648765505916883010255089360093766368234064464226210010353708126770948337161189928437420210346853598603850511248549393278748351528178579298715482974931755268865022811056668669502182879610768435899998774661691330531328668283088897520416035894092251825730626061238227606612047889249506059

noncomputable def number : ℕ := 59 * multiplier * (2 * 59^1000)^(A 6)

private theorem totient_dvd : modulus.totient ∣ A 6 := by
  have large : 600001 ≤ A 2 := by rw [A_eq]; decide
  have hm : modulus ≤ A 3 := by
    rw [A_succ 2]
    have hp := Nat.factorial_mul_pow_le_factorial (m := 1) (n := 600000)
    exact le_trans (by decide +kernel) (hp.trans (Nat.factorial_le large))
  rw [A_succ 5]
  exact Nat.dvd_factorial (Nat.totient_pos.mpr (by decide +kernel))
    ((Nat.totient_le _).trans (hm.trans (A_mono (by decide))))

private theorem scale_eq (L : ℕ) : scale L = 59 * (2*59^1000)^L := by
  rw [scale,mul_pow,← pow_mul,pow_succ]
  ring

private theorem scale_mod : scale (A 6) ≡ 59 [MOD modulus] := by
  have h : Nat.Coprime (2*59^1000) modulus := by decide +kernel
  obtain ⟨k,e⟩ := totient_dvd
  rw [scale_eq,e,pow_mul]
  simpa only [one_pow,mul_one] using ((Nat.ModEq.pow_totient h).pow k).mul_left 59

private theorem packed (L : ℕ) : N L ≡ 59 * multiplier [MOD modulus] := by
  unfold N
  exact (Nat.chineseRemainder _ _ _).property.2.trans (by decide +kernel)

theorem identity : N (A 6) = number := by
  obtain ⟨c,_,ub,lo,h⟩ := Family.multiplier (A 6)
  have e := packed (A 6)
  rw [h] at e
  have e59 := (scale_mod.symm.mul_right c).trans e
  have u : c ≡ multiplier [MOD modulus] :=
    Nat.ModEq.cancel_left_of_coprime (by decide +kernel) e59
  have v : c ≡ multiplier [MOD 354] := lo.trans (by decide +kernel)
  have same := (Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel)).mp ⟨v,u⟩
  have hc : c = multiplier := same.eq_of_lt_of_lt ub (by decide +kernel)
  rw [h,hc,scale_eq,number]
  ac_rfl

theorem missing : ¬Writes 3 (number:ℝ) := by
  rw [← identity]
  exact smaller_missing

#print axioms missing
#print axioms identity

end ThreeFours.SmallerWitness
