import Math.ThreeFours.Growth

/-!
# Recovering the two depths

For a fixed target N and a fixed one-digit magnitude Z other than 0 or 1,
the map (a,b) ↦ Z^a N^b on the integer lattice is injective. The signs in
the three scaling equations select three quadrants. The absolute values
of the coordinates recover s and k+s. The first three scaling rows use
both depths. In the power row the exponent already absorbs s.
-/
namespace ThreeFours.QDomain.DepthGeometry
open Table

variable {N k s l t : ℕ} {Z B C Q : ℚ}

theorem independent (hn : Test N) (hz : Digit Z) (pos : 0 < Z) (unit : Z ≠ 1)
    {a b c d : ℤ} (e : Z^a * (N:ℚ)^b = Z^c * (N:ℚ)^d) : a = c ∧ b = d := by
  have npos : (0:ℚ) < N := by exact_mod_cast (show 0 < N by have := hn.large; omega)
  have rel : Z^(a-c) = (N:ℚ)^(d-b) := by
    rw [zpow_sub₀ pos.ne',zpow_sub₀ npos.ne',div_eq_div_iff (by positivity) (by positivity)]
    exact e.trans (mul_comm _ _)
  obtain ⟨w,hw⟩ := hn.unit_weight
  have lin := congrArg (weight w) rel
  rw [weight_pow,weight_pow,hw,mul_one] at lin
  by_cases h : a = c
  · rw [h,sub_self,zero_mul] at lin
    exact ⟨h,by omega⟩
  have on_line : Z = (N:ℚ)^(weight w Z) := by
    apply (zpow_left_inj₀ pos.le (by positivity) (sub_ne_zero.mpr h)).mp
    rw [← zpow_mul,mul_comm (weight w Z),lin,rel]
  have nz : weight w Z ≠ 0 := by
    intro h0
    exact unit (by rw [on_line,h0,zpow_zero])
  have hit : Hit N Z := ⟨_,nz,by rw [abs_of_pos pos]; exact on_line⟩
  exact (hit.not_level hn (level hz.2)).elim

/-- The two axes of the lattice have lengths 2^s and 2^(k+s). -/
theorem coordinates (hn : Test N) (pos : 0 < Z)
    (sc : Scale ((N:ℚ)^(2^k:ℕ)) Z B) (e : B^(2^s:ℕ) = Q) :
    ∃ a b : ℤ, a.natAbs = 2^s ∧ b.natAbs = 2^(k+s) ∧ Q = Z^a * (N:ℚ)^b := by
  have npos : (0:ℚ) < N := by exact_mod_cast (show 0 < N by have := hn.large; omega)
  rw [← e]
  rcases sc with eq|eq|eq
  · refine ⟨-↑(2^s:ℕ),↑(2^(k+s):ℕ),by simp,by simp,?_⟩
    rw [zpow_neg,zpow_natCast,zpow_natCast,pow_add,pow_mul,eq,mul_pow]
    field_simp
  · refine ⟨↑(2^s:ℕ),↑(2^(k+s):ℕ),by simp,by simp,?_⟩
    rw [zpow_natCast,zpow_natCast,pow_add,pow_mul,eq,mul_pow,mul_comm]
  · refine ⟨↑(2^s:ℕ),-↑(2^(k+s):ℕ),by simp,by simp,?_⟩
    rw [zpow_neg,zpow_natCast,zpow_natCast,pow_add,pow_mul,eq,mul_pow]
    field_simp

/-- Even allowing different choices of the last product or quotient,
a fixed Q and a nontrivial Z determine the two depths separately. -/
theorem depths_unique (hn : Test N) (hz : Digit Z) (pos : 0 < Z) (unit : Z ≠ 1)
    (left : Scale ((N:ℚ)^(2^k:ℕ)) Z B) (right : Scale ((N:ℚ)^(2^l:ℕ)) Z C)
    (e : B^(2^s:ℕ) = Q) (f : C^(2^t:ℕ) = Q) : k = l ∧ s = t := by
  obtain ⟨a,b,ha,hb,u⟩ := coordinates hn pos left e
  obtain ⟨c,d,hc,hd,v⟩ := coordinates hn pos right f
  obtain ⟨rfl,rfl⟩ := independent hn hz pos unit (u.symm.trans v)
  have h := Nat.pow_right_injective (by decide : 2 ≤ 2) (ha.symm.trans hc)
  have g := Nat.pow_right_injective (by decide : 2 ≤ 2) (hb.symm.trans hd)
  exact ⟨by omega,h⟩

/-- If the free rational exponent absorbs the inner roots, the same
two coordinates still determine the outer depth. -/
theorem power_unique (hn : Test N) (hz : Digit Z) (pos : 0 < Z) (unit : Z ≠ 1)
    (left : Scale ((N:ℚ)^(2^k:ℕ)) Z B) (right : Scale ((N:ℚ)^(2^l:ℕ)) Z C)
    (e : Power B Q) (f : Power C Q) : k = l := by
  obtain ⟨a,b,ha,hb,u⟩ := coordinates (s:=0) hn pos left (Q:=B) (by simp)
  obtain ⟨c,d,hc,hd,v⟩ := coordinates (s:=0) hn pos right (Q:=C) (by simp)
  simp only [pow_zero,add_zero] at ha hb hc hd
  obtain ⟨i,m,hm,ei⟩ := e
  obtain ⟨j,n,hn',fj⟩ := f
  have jnz : j ≠ 0 := by
    intro hj
    have eq : Z^(c*(n:ℤ)) * (N:ℚ)^(d*(n:ℤ)) = Z^(0:ℤ) * (N:ℚ)^(0:ℤ) := by
      rw [zpow_mul,zpow_mul,← mul_zpow,← v,zpow_natCast,fj,hj]
      simp
    have z := congrArg Int.natAbs (independent hn hz pos unit eq).1
    simp [Int.natAbs_mul,hc,hn'.ne'] at z
  have eq : B^((m:ℤ)*j) = C^((n:ℤ)*i) := by
    rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,ei,fj,← zpow_mul,← zpow_mul,mul_comm i]
  rw [u,v,mul_zpow,mul_zpow,← zpow_mul,← zpow_mul,← zpow_mul,← zpow_mul] at eq
  obtain ⟨e₁,e₂⟩ := independent hn hz pos unit eq
  have h₁ := congrArg Int.natAbs e₁
  have h₂ := congrArg Int.natAbs e₂
  simp only [Int.natAbs_mul,ha,hb,hc,hd,one_mul,Int.natAbs_natCast] at h₁ h₂
  rw [← h₁] at h₂
  exact Nat.pow_right_injective (by decide : 2 ≤ 2)
    (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hm (Int.natAbs_pos.mpr jnz)) h₂)

/-- When Z = 1, moving a square from one axis to the other gives a
genuine collision in the scale equations. No digit claim about Q is made. -/
theorem unit_collision (n : ℚ) :
    Scale (n^(2^(1:ℕ):ℕ)) 1 (n^2) ∧ (n^2)^(2^(0:ℕ):ℕ) = n^2 ∧
    Scale (n^(2^(0:ℕ):ℕ)) 1 n ∧ n^(2^(1:ℕ):ℕ) = n^2 := by simp [Scale]

end ThreeFours.QDomain.DepthGeometry

#print axioms ThreeFours.QDomain.DepthGeometry.depths_unique
#print axioms ThreeFours.QDomain.DepthGeometry.power_unique
#print axioms ThreeFours.QDomain.DepthGeometry.unit_collision
