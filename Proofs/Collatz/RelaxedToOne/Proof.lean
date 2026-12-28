-- Adapted from @vjeranc, Left to Solve PR 368327, with a second interval proof.
-- See ../../../Math/Collatz/LICENSE and ../../../Math/Collatz/NOTICE.
import Proofs.Collatz.RelaxedToOne.Statement
import Math.Shared.CollatzStaircase

/-!
# Relaxed Collatz

Companion to Vjeran Crnjak's AI-assisted proof, with corollaries developed
using Codex. The imported module is extracted from the merged file at
https://github.com/lefttosolve2/open-math-agents/pull/368327.

* reach_one answers MathOverflow 216358 by negating Stair.join.
* offset_window and window_path use the single grid box (190, 195).
* near_double gives all targets b in [1.99a, 2.01a] with b = 1 mod 3
  when a >= 250.
* via_interval proves the general theorem from near_double. This second
  proof only needs the finite certificate, the word interpretation and
  the density theorem from Stair.
-/
namespace RelaxedCollatz

private lemma reflect_walk {a b : ℤ} (ha : a < 0) (h : Stair.Walk a b) :
    Reaches (-a).toNat (-b).toNat := by
  induction h with
  | refl => exact .refl
  | @tail x y w h ih =>
    have hx := (Stair.sign w).2 ha
    apply ih.tail
    rcases h with h | h
    · exact Or.inr ⟨⟨(-y).toNat, by omega⟩, by omega⟩
    · exact Or.inl (by omega)

theorem reach (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hu : ¬ 3 ∣ y) :
    Reaches x y := by
  have w : Stair.Walk (-(x:ℤ)) (-(y:ℤ)) :=
    Stair.join (Or.inr ⟨by omega, by omega⟩) (by omega)
      (fun _ => Stair.closed) (fun _ _ => Stair.cases_ok) Stair.init
  simpa using reflect_walk (by omega) w

/-- The direction in Max Alekseyev's question, with no restriction modulo 3 on n. -/
theorem reach_one (n : ℕ) (hn : 0 < n) : Reaches n 1 :=
  reach n 1 hn (by decide) (by decide)


/-! A short interval of attainable offsets from one box of the same certificate. -/
open Stair

private def included (u v : ℕ) : Bool :=
  let t := 54 * code 3 u + code 2 v
  decide (t < 864 ∧ U 3 t = u ∧ U 2 t = v) && (masks 190 195).testBit t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma box :
    ∀ u : Fin 16, ∀ v : Fin 27, included (2*u.val+1) (3*v.val+1) = true := by
  decide +kernel

private lemma in_bin {a x p k : ℕ} (hp : prime p)
    (bounds : 100 * grid p k ≤ 142 * den p ∧ 145 * den p ≤ 100 * grid p (k+1))
    (h : 142*a < 100*x ∧ 100*x < 145*a) : bin p a x k := by
  constructor
  · nlinarith only [Nat.mul_le_mul_right a bounds.1, Nat.mul_lt_mul_of_pos_left h.1 (den_pos hp)]
  · nlinarith only [Nat.mul_le_mul_right a bounds.2, Nat.mul_lt_mul_of_pos_left h.2 (den_pos hp)]

/-- An odd X with X ≡ Q (mod 3) is attainable if both quotients X/P and X/Q
lie strictly between 1.42 and 1.45. Here P and Q are powers of 3 and 2. -/
theorem offset_window {P Q X : ℕ} (hp : cap 3 P) (hq : cap 2 Q) (hx : 20 ≤ X)
    (hodd : X % 2 = 1) (hmod : X % 3 = Q % 3)
    (hP : 142*P < 100*X ∧ 100*X < 145*P)
    (hQ : 142*Q < 100*X ∧ 100*X < 145*Q) : E P Q (X+1) := by
  obtain ⟨c,hc⟩ := hp.inv (Or.inl rfl)
  obtain ⟨d,hd⟩ := hq.inv (Or.inr rfl)
  have hc2 : c % 2 = 1 := by
    have h : P*c % 32 = 1 := hc
    have h' : (P*c) % 2 = 1 := by omega
    rw [Nat.mul_mod] at h'
    by_contra e
    have : c % 2 = 0 := by omega
    simp [this] at h'
  have hu : X*c % 2 = 1 := by rw [Nat.mul_mod, hodd, hc2]
  have hv : X*d % 3 = 1 := by
    have h : Q*d % 81 = 1 := hd
    have h' : Q*d % 3 = 1 := by omega
    rw [Nat.mul_mod, hmod, ← Nat.mul_mod, h']
  let u : Fin 16 := ⟨X*c%32 / 2, by omega⟩
  let v : Fin 27 := ⟨X*d%81 / 3, by omega⟩
  have h := box u v
  rw [show 2*u.val+1 = X*c%32 by dsimp [u]; omega,
      show 3*v.val+1 = X*d%81 by dsimp [v]; omega] at h
  simp only [included, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht,hu',hv'⟩,hm⟩ := h
  apply staircase hx (by decide) (by decide) (by decide) (by decide) ht _ _ hm
    (fun _ => closed) (fun _ _ => cases_ok)
  · refine ⟨hp, in_bin (Or.inl rfl) (by decide) hP, (tag.inv hc).mpr ?_⟩
    rw [hu']
    exact Nat.mod_modEq _ _ |>.symm
  · refine ⟨hq, in_bin (Or.inr rfl) (by decide) hQ, (tag.inv hd).mpr ?_⟩
    rw [hv']
    exact Nat.mod_modEq _ _ |>.symm

/-- If the corresponding affine map sends a to b, every halving is exact. -/
theorem window_path {a b P Q X : ℕ} (ha : 0 < a) (hp : cap 3 P) (hq : cap 2 Q)
    (hx : 20 ≤ X) (hodd : X % 2 = 1) (hmod : X % 3 = Q % 3)
    (hP : 142*P < 100*X ∧ 100*X < 145*P)
    (hQ : 142*Q < 100*X ∧ 100*X < 145*Q)
    (he : P*(2*a+1) + X = Q*b) : Reaches a b := by
  have h := offset_window hp hq hx hodd hmod hP hQ
  have w : Walk (-(a:ℤ)) (-(b:ℤ)) := by
    apply h.path
    have eq : (P:ℤ)*(2*a+1) + X = Q*(b:ℤ) := by exact_mod_cast he
    push_cast
    linarith only [eq]
  simpa using reflect_walk (by omega) w



/-- All sufficiently close targets to 2a in the class 1 mod 3 are reachable. -/
theorem near_double {a b : ℕ} (ha : 250 ≤ a) (hlo : 199*a ≤ 100*b)
    (hhi : 100*b ≤ 201*a) (hm : b % 3 = 1) : Reaches a b := by
  let A : ℝ := 2*a + 1
  let l : ℝ := (b - 287/200) / A
  let u : ℝ := (b - 2869/2000) / A
  have ra : (250:ℝ) ≤ a := by exact_mod_cast ha
  have rl : 199*(a:ℝ) ≤ 100*b := by exact_mod_cast hlo
  have rh : 100*(b:ℝ) ≤ 201*a := by exact_mod_cast hhi
  have hA : 0 < A := by unfold A; positivity
  have hl : 99/100 < l := by
    apply (lt_div_iff₀ hA).mpr
    unfold A
    linarith
  have hu : u < 101/100 := by
    apply (div_lt_iff₀ hA).mpr
    unfold A
    linarith
  have hlu : l < u := (div_lt_div_iff_of_pos_right hA).mpr (by linarith)
  obtain ⟨i,j,h1,h2⟩ := ratios 4 5 (show 0 < l by linarith) hlu
  let P := 3^(4+8*i)
  let Q := 2^(5+54*j)
  have ht : l < (P:ℝ)/Q ∧ (P:ℝ)/Q < u := by
    unfold P Q
    push_cast
    exact ⟨h1, h2⟩
  have hq : (0:ℝ) < Q := by unfold Q; positivity
  have hpq : 99*Q < 100*P ∧ 100*P < 101*Q := by
    have e := (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 100) hq).mp (hl.trans ht.1)
    have f := (div_lt_div_iff₀ hq (by norm_num : (0:ℝ) < 100)).mp (ht.2.trans hu)
    exact_mod_cast (show 99*(Q:ℝ) < 100*P ∧ 100*(P:ℝ) < 101*Q by constructor <;> linarith)
  have e := (div_lt_div_iff₀ hA hq).mp ht.1
  have f := (div_lt_div_iff₀ hq hA).mp ht.2
  unfold A at e f
  have low : 2869*Q + 2000*(P*(2*a+1)) < 2000*(Q*b) := by
    exact_mod_cast (show 2869*(Q:ℝ) + 2000*(P*(2*(a:ℝ)+1)) < 2000*(Q*(b:ℝ)) by
      linarith only [f])
  have high : 200*(Q*b) < 287*Q + 200*(P*(2*a+1)) := by
    exact_mod_cast (show 200*(Q*(b:ℝ)) < 287*(Q:ℝ) + 200*(P*(2*(a:ℝ)+1)) by
      linarith only [e])
  have big : 32 ≤ Q := by
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 5 ≤ 5+54*j by omega)
  let X := Q*b - P*(2*a+1)
  have eq : P*(2*a+1) + X = Q*b := by unfold X; omega
  have odd : X % 2 = 1 := by
    have hP : P % 2 = 1 := by unfold P; rw [Nat.pow_mod]; norm_num
    have hQ : Q % 2 = 0 := by unfold Q; rw [Nat.pow_mod, Nat.mod_self, zero_pow (by omega : 5+54*j ≠ 0), Nat.zero_mod]
    have t := congrArg (· % 2) eq
    rw [Nat.add_mod, Nat.mul_mod, hP, Nat.mul_mod Q, hQ] at t
    omega
  have mod3 : X % 3 = Q % 3 := by
    have hP : P % 3 = 0 := by unfold P; rw [Nat.pow_mod, Nat.mod_self, zero_pow (by omega : 4+8*i ≠ 0), Nat.zero_mod]
    have t := congrArg (· % 3) eq
    rw [Nat.add_mod, Nat.mul_mod, hP, Nat.mul_mod Q, hm] at t
    omega
  exact window_path (by omega) ⟨4+8*i, rfl⟩ ⟨5+54*j, rfl⟩ (by omega)
    odd mod3 (by omega) (by omega) eq



private lemma first_segment (n r : ℕ) :
    ∃ a : ℕ, Reaches n a ∧ 2*a + 1 = 3^r*(2*n+1) := by
  induction r with
  | zero => exact ⟨n, .refl, by simp⟩
  | succ r ih =>
    obtain ⟨a, w, h⟩ := ih
    refine ⟨3*a+1, w.tail (Or.inl rfl), ?_⟩
    rw [pow_succ', mul_assoc, ← h]
    ring

private lemma last_segment (m s : ℕ) : Reaches (2^s*m) m := by
  induction s with
  | zero => simp only [pow_zero, one_mul]; exact .refl
  | succ s ih =>
    rw [pow_succ', mul_assoc]
    exact .head (Or.inr ⟨⟨2^s*m, by omega⟩, by omega⟩) ih

/-- A second proof of reachability, following the short interval argument. -/
theorem via_interval (n m : ℕ) (_hn : 0 < n) (hm : 0 < m) (hu : ¬ 3 ∣ m) :
    Reaches n m := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 2^t*m % 3 = 1 := by
    by_cases h : m % 3 = 1
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by rw [pow_one]; omega⟩
  let A : ℝ := 2*n+1
  have rm : (0:ℝ) < m := by exact_mod_cast hm
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨i,j,h1,h2⟩ := Stair.ratios 8 t (l := 999*m/(1000*A)) (u := 1001*m/(1000*A))
    (by positivity) ((div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith))
  let r := 8+8*i
  let s := t+54*j
  obtain ⟨a, wa, ea⟩ := first_segment n r
  let b := 2^s*m
  have large : 3^8 ≤ 3^r := pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) (by unfold r; omega)
  have ha : 250 ≤ a := by
    have := Nat.mul_le_mul_left (3^r) (by omega : 1 ≤ 2*n+1)
    omega
  have hb : b % 3 = 1 := by
    unfold b s
    rw [pow_add, pow_mul, mul_right_comm, Nat.mul_mod, ht, Nat.pow_mod (2^54)]
    norm_num
  have e := (div_lt_div_iff₀ (by positivity : 0 < (1000:ℝ)*A)
    (by positivity : 0 < (2:ℝ)^(t+54*j))).mp h1
  have f := (div_lt_div_iff₀ (by positivity : 0 < (2:ℝ)^(t+54*j))
    (by positivity : 0 < (1000:ℝ)*A)).mp h2
  unfold A at e f
  have L : 999*b < 1000*(2*a+1) := by
    rw [ea]
    unfold b s r
    exact_mod_cast (show 999*((2:ℝ)^(t+54*j)*m) < 1000*((3:ℝ)^(8+8*i)*(2*n+1)) by
      linarith only [e])
  have H : 1000*(2*a+1) < 1001*b := by
    rw [ea]
    unfold b s r
    exact_mod_cast (show 1000*((3:ℝ)^(8+8*i)*(2*n+1)) < 1001*((2:ℝ)^(t+54*j)*m) by
      linarith only [f])
  exact wa.trans ((near_double ha (by omega) (by omega) hb).trans (last_segment m s))

end RelaxedCollatz

theorem Proofs.Collatz.RelaxedToOne.proof : Proofs.Collatz.RelaxedToOne.Statement :=
  RelaxedCollatz.reach_one
