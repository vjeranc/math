import Math.Shared.CollatzStaircase

/-! Primitive lattice points in irrational strips.

A small positive step m*A - n*B can be taken primitive by dividing out
the gcd. On the adjacent lattice line m*b - n*a = 1, every point (a,b)
is primitive, and the same small step is available. -/
namespace RelaxedCollatz.Dyck

private lemma small_step {A B ε : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hi : Irrational (A/B)) (he : 0 < ε) :
    ∃ m n : ℕ, Nat.Coprime m n ∧ 0 < m*A - n*B ∧ m*A - n*B < ε := by
  obtain ⟨i,j,h,k⟩ := Stair.multiples hA hB he hi
  have hi' : 0 < i := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h', Nat.cast_zero, zero_mul] at h
    linarith [show 0 ≤ (j:ℝ)*B by positivity]
  let g := i.gcd j
  have hg : 0 < g := Nat.gcd_pos_of_pos_left j hi'
  have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have h₁ : ((i/g:ℕ):ℝ)*g = i := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left i j)
  have h₂ : ((j/g:ℕ):ℝ)*g = j := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right i j)
  have e : (((i/g:ℕ):ℝ)*A - ((j/g:ℕ):ℝ)*B)*g = i*A-j*B := by
    rw [sub_mul, mul_right_comm _ A, mul_right_comm _ B, h₁, h₂]
  refine ⟨i/g, j/g, Nat.coprime_div_gcd_div_gcd hg, ?_⟩
  have hp := pos_of_mul_pos_left (e.symm ▸ h : 0 < _ * (g:ℝ)) (by positivity)
  exact ⟨hp, by nlinarith only [k, e, mul_le_mul_of_nonneg_left hg' hp.le]⟩

private lemma positive_strip (N : ℕ) {A B l u : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hi : Irrational (A/B)) (hl : 0 < l) (hu : l < u) :
    ∃ a b : ℕ, N < a ∧ N < b ∧ Nat.Coprime a b ∧ (a:ℝ)*A - b*B ∈ Set.Ioo l u := by
  obtain ⟨m,n,hc,hd,hδ⟩ := small_step hA hB hi
    (show 0 < min (u-l) (min A B / (N+1:ℝ)) by positivity)
  let δ : ℝ := m*A - n*B
  have hδ₁ : δ < u-l := (lt_min_iff.mp hδ).1
  have hδ₂ : δ * (N+1:ℝ) < min A B :=
    (lt_div_iff₀ (show 0 < (N+1:ℝ) by positivity)).mp (lt_min_iff.mp hδ).2
  obtain ⟨da,db⟩ := lt_min_iff.mp hδ₂
  have hz := Nat.gcd_eq_gcd_ab m n
  rw [hc.gcd_eq_one, Nat.cast_one] at hz
  let c := -m.gcdB n
  let d := m.gcdA n
  let f : ℝ := c*A - d*B
  let k := ⌊(l-f)/δ⌋ + 1
  let a : ℤ := c + k*m
  let b : ℤ := d + k*n
  have det : (m:ℤ)*b - (n:ℤ)*a = 1 := by
    unfold a b c d
    linear_combination -hz
  have hit : (a:ℝ)*A - (b:ℝ)*B ∈ Set.Ioo l u := by
    have low := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((l-f)/δ))
    have high := (le_div_iff₀ hd).mp (Int.floor_le ((l-f)/δ))
    have e : (a:ℝ)*A - (b:ℝ)*B = f + ((⌊(l-f)/δ⌋ : ℝ)+1)*δ := by
      have hk : (k:ℝ) = (⌊(l-f)/δ⌋ : ℝ)+1 := by unfold k; push_cast; rfl
      rw [← hk]
      unfold a b f δ
      push_cast
      ring
    rw [e]
    change 0 < δ at hd
    change l-f < _ * δ at low
    change _ * δ ≤ l-f at high
    constructor <;> linarith only [low, high, hδ₁]
  have det' : (m:ℝ)*b - (n:ℝ)*a = 1 := by exact_mod_cast det
  have hit' := hl.trans hit.1
  have ha : (N:ℝ) < a := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    unfold δ at db
    nlinarith only [db, hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hit'.le,
      congrArg (· * B) det']
  have hb : (N:ℝ) < b := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    unfold δ at da
    nlinarith only [da, hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hit'.le,
      congrArg (· * A) det']
  have ia : (N:ℤ) < a := by exact_mod_cast ha
  have ib : (N:ℤ) < b := by exact_mod_cast hb
  have ea := Int.toNat_of_nonneg (show 0 ≤ a by omega)
  have eb := Int.toNat_of_nonneg (show 0 ≤ b by omega)
  refine ⟨a.toNat,b.toNat,by omega,by omega,?_,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, ea, eb,
      ← Int.isCoprime_iff_gcd_eq_one]
    exact ⟨-(n:ℤ), (m:ℤ), by linear_combination det⟩
  · rw [show (a.toNat:ℝ) = a by exact_mod_cast ea, show (b.toNat:ℝ) = b by exact_mod_cast eb]
    exact hit

open Real

/-- The ratios 3^a / 2^b are dense even for arbitrarily large coprime a,b. -/
theorem primitive_ratios (N : ℕ) {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    ∃ a b : ℕ, N < a ∧ N < b ∧ Nat.Coprime a b ∧ (3:ℝ)^a / 2^b ∈ Set.Ioo l u := by
  have h₃ : 0 < log 3 := log_pos (by norm_num)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hi : Irrational (log 3 / log 2) := by
    rintro ⟨q,hq⟩
    apply Stair.log_irr
    refine ⟨q*8/54, ?_⟩
    rw [log_pow, log_pow]
    push_cast
    rw [hq]
    ring
  have lt := log_lt_log hl hu
  obtain ⟨a,b,ha,hb,hc,h₁,h₂'⟩ : ∃ a b : ℕ, N < a ∧ N < b ∧ Nat.Coprime a b ∧
      (a:ℝ)*log 3 - b*log 2 ∈ Set.Ioo (log l) (log u) := by
    by_cases h : 0 < log u
    · obtain ⟨a,b,ha,hb,hc,h₁,h₂'⟩ := positive_strip N h₃ h₂ hi
        (show 0 < (max (log l) 0 + log u)/2 by linarith [le_max_right (log l) 0])
        (show (max (log l) 0 + log u)/2 < log u by linarith [max_lt lt h])
      exact ⟨a,b,ha,hb,hc,by linarith [le_max_left (log l) 0],h₂'⟩
    · have hrev : Irrational (log 2 / log 3) := by simpa using hi.inv
      obtain ⟨b,a,hb,ha,hc,h₁,h₂'⟩ := positive_strip N h₂ h₃ hrev
        (show 0 < (-log u - log l)/2 by linarith)
        (show (-log u - log l)/2 < -log l by linarith)
      exact ⟨a,b,ha,hb,hc.symm,by linarith,by linarith⟩
  refine ⟨a,b,ha,hb,hc,?_⟩
  rw [Set.mem_Ioo, ← log_lt_log_iff hl (by positivity),
    ← log_lt_log_iff (by positivity) (hl.trans hu), log_div (by positivity) (by positivity),
    log_pow, log_pow]
  exact ⟨h₁,h₂'⟩

end RelaxedCollatz.Dyck
