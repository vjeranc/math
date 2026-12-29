-- The interval estimates adapt Proofs.Collatz.RelaxedToOne.Proof.
-- See ../../../Math/Collatz/LICENSE and ../../../Math/Collatz/NOTICE.
import Proofs.Collatz.RationalDyck.Rotation
import Proofs.Collatz.RationalDyck.Density
import Proofs.Collatz.RelaxedToOne.Proof

/-! A rational Dyck strengthening of relaxed Collatz reachability.
The single box (190,195) is enough. Padding adds empty rows and columns,
so the weight is unchanged while the bounding powers grow. -/
namespace RelaxedCollatz.Dyck
open Move

/-- Choose the numbers of empty rows and columns. -/
private theorem padding (x y : ℕ) (hy : 0 < y) (hu : ¬ 3 ∣ y) :
    ∃ r s : ℕ, 8 ≤ r ∧ 4 ≤ s ∧ (2^s*y) % 3 = 1 ∧
      999*(2^s*y) < 1000*(3^r*(2*x+1)) ∧ 1000*(3^r*(2*x+1)) < 1001*(2^s*y) := by
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℕ, 4 ≤ t ∧ 2^t*y % 3 = 1 := by
    by_cases h : y % 3 = 1
    · exact ⟨4, by decide, by norm_num; omega⟩
    · exact ⟨5, by decide, by norm_num; omega⟩
  let A : ℝ := 2*x+1
  have ry : (0:ℝ) < y := by exact_mod_cast hy
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨i,j,h1,h2⟩ := Stair.ratios 8 t (l := 999*y/(1000*A)) (u := 1001*y/(1000*A))
    (by positivity) ((div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith))
  refine ⟨8+8*i, t+54*j, by omega, by omega, ?_, ?_⟩
  · rw [pow_add, pow_mul, mul_right_comm, Nat.mul_mod, ht', Nat.pow_mod (2^54)]
    norm_num
  have e := (div_lt_div_iff₀ (by positivity : 0 < (1000:ℝ)*A)
    (by positivity : 0 < (2:ℝ)^(t+54*j))).mp h1
  have f := (div_lt_div_iff₀ (by positivity : 0 < (2:ℝ)^(t+54*j))
    (by positivity : 0 < (1000:ℝ)*A)).mp h2
  unfold A at e f
  constructor
  · exact_mod_cast (show 999*((2:ℝ)^(t+54*j)*y) < 1000*((3:ℝ)^(8+8*i)*(2*x+1)) by
      linarith only [e])
  · exact_mod_cast (show 1000*((3:ℝ)^(8+8*i)*(2*x+1)) < 1001*((2:ℝ)^(t+54*j)*y) by
      linarith only [f])

/-- Target the window for the inner exponents i,j with coprimality imposed
on the final exponents r+i and s+j. The staircase's second power is doubled. -/
private theorem shifted_ratios (r s N : ℕ) {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    ∃ i j : ℕ, N < r+i ∧ N < s+j ∧ Nat.Coprime (r+i) (s+j) ∧ 4 ≤ i ∧ 4 ≤ j ∧
      (3:ℝ)^i / (2 * 2^j) ∈ Set.Ioo l u := by
  let C := (2:ℝ) * 3^r / 2^s
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨a,b,ha,hb,hc,h⟩ := primitive_ratios (r+s+N+4)
    (mul_pos hl hC) (mul_lt_mul_of_pos_right hu hC)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ a by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ b by omega)
  have e : (3:ℝ)^(r+i) / 2^(s+j) = 3^i / (2*2^j) * C := by
    unfold C
    rw [pow_add, pow_add]
    field_simp
  rw [e] at h
  exact ⟨i,j,by omega,by omega,hc,by omega,by omega,
    (mul_lt_mul_iff_left₀ hC).mp h.1, (mul_lt_mul_iff_left₀ hC).mp h.2⟩

/-- A and B are the padded quantities 3^r (2x+1) and 2^s y. -/
private theorem inner (r s N A B : ℕ) (ha : 500 ≤ A) (ho : A % 2 = 1)
    (hm : B % 3 = 1) (hlo : 999*B < 1000*A) (hhi : 1000*A < 1001*B) :
    ∃ i j z : ℕ, N < r+i ∧ N < s+j ∧ Nat.Coprime (r+i) (s+j) ∧
      Stair.E (3^i) (2 * 2^j) z ∧ 3^i*A + z = 2 * 2^j*B + 1 ∧
      0 < z ∧ z < 2 * 3^i ∧ z < 4 * 2^j := by
  let l : ℝ := (B - 287/200) / A
  let u : ℝ := (B - 2869/2000) / A
  have ra : (500:ℝ) ≤ A := by exact_mod_cast ha
  have rl : 999*(B:ℝ) < 1000*A := by exact_mod_cast hlo
  have rh : 1000*(A:ℝ) < 1001*B := by exact_mod_cast hhi
  have hA : 0 < (A:ℝ) := by linarith
  have hl : 99/100 < l := (lt_div_iff₀ hA).mpr (by linarith)
  have hu : u < 101/100 := (div_lt_iff₀ hA).mpr (by linarith)
  have hlu : l < u := (div_lt_div_iff_of_pos_right hA).mpr (by linarith)
  obtain ⟨i,j,h1,h2,hc,hi,hj,hij⟩ := shifted_ratios r s N (show 0 < l by linarith) hlu
  let P := 3^i
  let Q := 2 * 2^j
  have ht : l < (P:ℝ)/Q ∧ (P:ℝ)/Q < u := by
    unfold P Q
    push_cast
    exact hij
  have hq : (0:ℝ) < Q := by unfold Q; positivity
  have hpq : 99*Q < 100*P ∧ 100*P < 101*Q := by
    have e := (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 100) hq).mp (hl.trans ht.1)
    have f := (div_lt_div_iff₀ hq (by norm_num : (0:ℝ) < 100)).mp (ht.2.trans hu)
    exact_mod_cast (show 99*(Q:ℝ) < 100*P ∧ 100*(P:ℝ) < 101*Q by constructor <;> linarith)
  have e := (div_lt_div_iff₀ hA hq).mp ht.1
  have f := (div_lt_div_iff₀ hq hA).mp ht.2
  have low : 2869*Q + 2000*(P*A) < 2000*(Q*B) := by
    exact_mod_cast (show 2869*(Q:ℝ) + 2000*(P*(A:ℝ)) < 2000*(Q*(B:ℝ)) by
      linarith only [f])
  have high : 200*(Q*B) < 287*Q + 200*(P*A) := by
    exact_mod_cast (show 200*(Q*(B:ℝ)) < 287*(Q:ℝ) + 200*(P*(A:ℝ)) by
      linarith only [e])
  have big : 32 ≤ Q := by
    have : 16 ≤ 2^j := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj
    unfold Q
    omega
  let X := Q*B - P*A
  have eq : P*A + X = Q*B := by unfold X; omega
  have odd : X % 2 = 1 := by
    have hP : P % 2 = 1 := by unfold P; rw [Nat.pow_mod]; norm_num
    have hQ : Q % 2 = 0 := by unfold Q; omega
    have t := congrArg (· % 2) eq
    rw [Nat.add_mod, Nat.mul_mod, hP, ho, Nat.mul_mod Q, hQ] at t
    omega
  have mod3 : X % 3 = Q % 3 := by
    have hP : P % 3 = 0 := by
      unfold P
      rw [Nat.pow_mod, Nat.mod_self, zero_pow (by omega : i ≠ 0), Nat.zero_mod]
    have t := congrArg (· % 3) eq
    rw [Nat.add_mod, Nat.mul_mod, hP, Nat.mul_mod Q, hm] at t
    omega
  have hE := offset_window (P := P) (Q := Q) ⟨i,rfl⟩ ⟨j+1,pow_succ' _ _ |>.symm⟩
    (by omega : 20 ≤ X) odd mod3 (by omega) (by omega)
  refine ⟨i,j,X+1,h1,h2,hc,hE,?_⟩
  change P*A + (X+1) = Q*B + 1 ∧ 0 < X+1 ∧ X+1 < 2 * P ∧ X+1 < 4 * 2^j
  have : Q = 2 * 2^j := rfl
  omega

private theorem enlarge {P Q z : ℕ} (h : Stair.E P Q z) (r s : ℕ) :
    Stair.E (3^r * P) (2^s * Q) z := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul]
    induction s with
    | zero => simpa
    | succ s ih => rw [pow_succ', mul_assoc]; exact .right ih
  | succ r ih => rw [pow_succ', mul_assoc]; exact .up ih

/-- The selected word simultaneously minimizes cell count and weighted sum
among all of its cyclic starting positions, with both minima strict. -/
theorem reach_minimal (x y N : ℕ) (_hx : 0 < x) (hy : 0 < y) (hu : ¬ 3 ∣ y) :
    ∃ w : List Move, Run x w y ∧ N < w.count U ∧ N < w.count D ∧
      Nat.Coprime (w.count U) (w.count D) ∧ Strict w ∧
      LeastRotation cells w ∧ LeastRotation twiceWeight w := by
  obtain ⟨r,s,hr,hs,hm,hlo,hhi⟩ := padding x y hy hu
  have h₃ : 6561 ≤ 3^r := pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) hr
  have h₂ : 16 ≤ 2^s := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hs
  have ha : 500 ≤ 3^r*(2*x+1) := by nlinarith
  have ho : (3^r*(2*x+1)) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, show (2*x+1) % 2 = 1 by omega]
    norm_num
  obtain ⟨i,j,z,hi,hj,hc,hE,e,hz,hp,hq⟩ := inner r s N _ _ ha ho hm hlo hhi
  have hE' : Stair.E (3^(r+i)) (2 * 2^(s+j)) z := by
    rw [pow_add, pow_add, mul_left_comm 2 (2^s)]
    exact enlarge hE r s
  have e' : 3^(r+i)*(2*x+1)+z = 2 * 2^(s+j)*y + 1 := by
    rw [pow_add, pow_add]
    nlinarith only [e]
  obtain ⟨w, hw, hP, hQ⟩ := word_of_stair hE' e'
  have hu' : r+i = w.count U := Nat.pow_right_injective (by decide : 2 ≤ 3) hP
  have hd' : s+j = w.count D := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hQ)
  rw [hu'] at hi hc
  rw [hd'] at hj hc
  rw [hu', hd'] at e'
  have eq : twiceWeight w = z := by
    have := hw.weight_eq
    omega
  have sp : 3 * twiceWeight w < 3 ^ w.count U := by
    rw [eq, ← hu', pow_add]
    nlinarith only [hp, Nat.mul_le_mul_right (3^i) h₃]
  have sq : 3 * twiceWeight w < 2 ^ w.count D := by
    rw [eq, ← hd', pow_add]
    nlinarith only [hq, Nat.mul_le_mul_right (2^j) h₂]
  have st := strict_of_small (by omega : 0 < twiceWeight w) hw hw.weight_eq sp sq
  exact ⟨w,hw,hi,hj,hc,st,strict_iff_least_cells.mp st,least_weight st sp sq⟩

/-- Arbitrarily large, coprime rational Dyck paths for relaxed Collatz. -/
theorem reach (x y N : ℕ) (hx : 0 < x) (hy : 0 < y) (hu : ¬ 3 ∣ y) :
    ∃ w : List Move, Run x w y ∧ N < w.count U ∧ N < w.count D ∧
      Nat.Coprime (w.count U) (w.count D) ∧ Strict w := by
  obtain ⟨w,r,h₁,h₂,hc,hs,_⟩ := reach_minimal x y N hx hy hu
  exact ⟨w,r,h₁,h₂,hc,hs⟩

/-- Exact characterization for paths with both moves. -/
theorem reach_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (∃ w, Run x w y ∧ 0 < w.count U ∧ 0 < w.count D ∧
      Nat.Coprime (w.count U) (w.count D) ∧ Strict w) ↔ ¬ 3 ∣ y := by
  constructor
  · rintro ⟨w, hw, hu, _⟩ h
    exact hu.ne' (hw.no_triples h).1
  · exact reach x y 0 hx hy

end RelaxedCollatz.Dyck

theorem Proofs.Collatz.RationalDyck.proof : Proofs.Collatz.RationalDyck.Statement :=
  RelaxedCollatz.Dyck.reach
