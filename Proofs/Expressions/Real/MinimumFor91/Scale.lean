import Proofs.Expressions.Real.MinimumFor91.Residues

/-! The two dyadic exponents are deliberately independent. After
clearing the inner roots we can combine the powers of 91. -/
namespace ThreeFours.NinetyOne
open QDomain QDomain.Checks QDomain.Depth Residues
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 199) := ⟨by decide⟩

def T (k : ℕ) : ℚ := 91^(2^k:ℕ)
theorem Tpos (k : ℕ) : 0 < T k := by unfold T; positivity
theorem Tpow (k s : ℕ) : (T k)^(2^s:ℕ) = T (k+s) := by
  unfold T; rw [pow_add (2:ℕ),pow_mul]

/-- Orient a ratio so that the one-digit factor is in the numerator. -/
def Stretch (Z U : ℚ) : Prop :=
  ∃ k s : ℕ, U = T k * Z^(2^s:ℕ) ∨ Z^(2^s:ℕ) = T k * U

def Rescaled (Z U : ℚ) : Prop :=
  Stretch Z U ∨ ∃ k s : ℕ, T k = U * Z^(2^s:ℕ)

variable {Z U B : ℚ}
theorem rescale {k s : ℕ} (f : Table.Scale (T k) Z B) (e : B^(2^s:ℕ) = U) :
    Rescaled Z U := by
  subst U
  rcases f with f|f|f
  · exact .inr ⟨k+s,s,by rw [← Tpow,f,mul_pow]⟩
  · exact .inl ⟨k+s,s,.inl (by rw [← Tpow,f,mul_pow])⟩
  exact .inl ⟨k+s,s,.inr (by rw [← Tpow,← mul_pow,← f])⟩

theorem Rescaled.orient (e : Rescaled Z U) (n : 0 < U) :
    Stretch Z U ∨ Stretch Z U⁻¹ := by
  rcases e with e|⟨k,s,f⟩
  · exact .inl e
  exact .inr ⟨k,s,.inr (by rw [f,mul_comm U,mul_inv_cancel_right₀ n.ne'])⟩

namespace Low
def ps : List ℕ := [2,31,43,73,127,131,37,61]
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

theorem low (w : Digit Z) (l : p Z ≤ 0) : ∃ z ∈ zs, Rep Z (z:V) := by
  obtain ⟨z,m,hz⟩ := digit ⟨w.1.le,w.2⟩
  refine ⟨z,included _ m ?_,hz⟩
  intro f
  have g := hz.project (by decide : 31 ∣ M)
  rw [(ZMod.natCast_eq_zero_iff z 31).mpr (Nat.dvd_of_mod_eq_zero f)] at g
  exact l.not_gt (Growth.high ⟨w.1.le,w.2⟩ w.1 g)

-- The ring representative is unique for each rational with admissible denominator.
theorem stretch (w : Digit Z) (l : p Z ≤ 0) (e : Stretch Z U) :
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

theorem rescaled (w : Digit Z) (l : p Z ≤ 0) (e : Rescaled Z U)
    {u : V} (hu : Rep U u) :
    ∃ t ∈ ts ++ ti, ∃ z ∈ zs ++ zi, ∃ s : ℕ,
      u = (t:V)*(z:V)^(2^s:ℕ) ∧ (t ∈ ts ∨ z ∈ zs) := by
  rcases e with e|⟨k,s,f⟩
  · obtain ⟨t,mt,z,mz,s,h⟩ := stretch w l e
    exact ⟨t,mt,z,List.mem_append_left _ mz,s,hu.unique h,.inr mz⟩
  obtain ⟨z,mz,hz⟩ := low w l
  obtain ⟨t,mt,rt⟩ := ok.hit k
  obtain ⟨i,mi,v⟩ := targetInverses _ mt
  change Rep (T k) (t:V) at rt
  rw [f] at rt
  have id := rt.unique (hu.mul (hz.pow (2^s:ℕ)))
  have tu : IsUnit (t:V) := isUnit_of_mul_isUnit_left (y:=(i:V)) (by rw [v]; exact isUnit_one)
  rw [id] at tu
  have u' := (isUnit_pow_iff (by positivity : (2^s:ℕ) ≠ 0)).mp (isUnit_of_mul_isUnit_right tu)
  obtain ⟨j,mj,a⟩ := inverses _ mz ((ZMod.isUnit_iff_coprime _ _).mp u')
  refine ⟨t,List.mem_append_left _ mt,j,List.mem_append_right _ mj,s,?_,.inl mt⟩
  rw [id,mul_assoc,← mul_pow,a,one_pow,mul_one]

end Low
end ThreeFours.NinetyOne
