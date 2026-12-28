import Math.Shared.NaturalExpressions.Alphabet
import Mathlib.Algebra.MvPolynomial.Eval

/-! Uniform in the *values* of d unit-price inputs.  Below D(s), every
    shortening of a formal optimum is an equality with a cheaper polynomial. -/
namespace ThreeFours.Quotient.Letters.Specialize
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 290000
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℕ

inductive Form {d : ℕ} : ℕ → Poly d → Prop where
  | var (r : Fin d) : Form 1 (X r)
  | add {i j : ℕ} {P Q : Poly d} : Form i P → Form j Q → Form (i+j) (P+Q)
  | mul {i j : ℕ} {P Q : Poly d} : Form i P → Form j Q → Form (i+j) (P*Q)

variable {d s k n : ℕ} {v : Fin d → ℕ} {P : Poly d}
def names (v : Fin d → ℕ) (x i : ℕ) := i=1 ∧ ∃ a, v a=x
def cheaper (d k : ℕ) := {Q : Poly d | ∃ i < k, Form i Q}

theorem pos (u : Form k P) : 0 < k := by
  induction u <;> omega

theorem finite_level (d k : ℕ) : {Q : Poly d | Form k Q}.Finite := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let S := ⋃ i ∈ Set.Iio k, {Q : Poly d | Form i Q}
    have hf : S.Finite := (Set.finite_Iio k).biUnion (fun i hi => ih i hi)
    have hX := Set.finite_range (fun r : Fin d => (X r : Poly d))
    apply (hX.union ((hf.image2 (· + ·) hf).union (hf.image2 (· * ·) hf))).subset
    intro Q hQ
    change Form k Q at hQ
    cases hQ with
    | var r => exact .inl ⟨r,rfl⟩
    | @add i j A B a b =>
      exact .inr (.inl (Set.mem_image2.mpr ⟨A,Set.mem_iUnion₂.mpr
        ⟨i,Nat.lt_add_of_pos_right (pos b),a⟩,B,Set.mem_iUnion₂.mpr
        ⟨j,Nat.lt_add_of_pos_left (pos a),b⟩,rfl⟩))
    | @mul i j A B a b =>
      exact .inr (.inr (Set.mem_image2.mpr ⟨A,Set.mem_iUnion₂.mpr
        ⟨i,Nat.lt_add_of_pos_right (pos b),a⟩,B,Set.mem_iUnion₂.mpr
        ⟨j,Nat.lt_add_of_pos_left (pos a),b⟩,rfl⟩))

theorem finite_cheaper (d k : ℕ) : (cheaper d k).Finite := by
  have hf : (⋃ i ∈ Set.Iio k, {Q : Poly d | Form i Q}).Finite :=
    (Set.finite_Iio k).biUnion (fun i _ => finite_level d i)
  apply hf.subset
  rintro Q ⟨i,hi,h⟩
  exact Set.mem_iUnion₂.mpr ⟨i,hi,h⟩

theorem substitute (v : Fin d → ℕ) (u : Form k P) :
    k ∈ costs (names v) id (eval v P) := by
  induction u with
  | var r => exact ⟨.atom (v r) 1 ⟨rfl,r,rfl⟩,by rw [eval_X]; rfl⟩
  | add _ _ h g =>
    obtain ⟨a,ha⟩ := h; obtain ⟨b,hb⟩ := g
    exact ⟨.add a b,by simp only [run,id_eq,ha,hb,map_add]⟩
  | mul _ _ h g =>
    obtain ⟨a,ha⟩ := h; obtain ⟨b,hb⟩ := g
    exact ⟨.mul a b,by simp only [run,id_eq,ha,hb,map_mul]⟩

theorem strip (hs : 4 ≤ s) (hv : ∀ i, s ≤ v i) (e : Tree (names v) k) :
    s ≤ run id e ∧ (run id e < numDerangements s →
      ∃ Q : Poly d, Form k Q ∧ eval v Q = run id e) := by
  have dg := der_grows hs
  have df : numDerangements s ≤ s.factorial := by
    have := (der_bounds (n:=s) (by omega)).2
    omega
  induction e with
  | atom x i h =>
    obtain ⟨rfl,r,rfl⟩ := h
    exact ⟨hv r,fun _ => ⟨X r,.var r,eval_X r⟩⟩
  | fact _ h =>
    have f := df.trans (Nat.factorial_le h.1)
    simp only [run,id_eq]
    constructor <;> intros <;> omega
  | der t h =>
    have f : numDerangements s ≤ numDerangements (run id t) := by
      rcases h.1.eq_or_lt with he|he
      · rw [he]
      have g := large_D hs he
      have z := Nat.mul_le_mul_right (numDerangements s) (show 1 ≤ s by omega)
      omega
    simp only [run,id_eq]
    constructor <;> intros <;> omega
  | pow a b h g =>
    have f := (df.trans (Nat.factorial_le_pow s)).trans
      ((Nat.pow_le_pow_left h.1 s).trans (Nat.pow_le_pow_right (by omega) g.1))
    simp only [run,id_eq]
    constructor <;> intros <;> omega
  | add a b h g =>
    simp only [run,id_eq]
    refine ⟨by omega,fun he => ?_⟩
    obtain ⟨A,u,hu⟩ := h.2 (by omega)
    obtain ⟨B,w,hw⟩ := g.2 (by omega)
    exact ⟨A+B,.add u w,by rw [map_add,hu,hw]⟩
  | mul a b h g =>
    have f := Nat.mul_le_mul_left (run id a) (show 1 ≤ run id b by omega)
    have z := Nat.mul_le_mul_right (run id b) (show 1 ≤ run id a by omega)
    simp only [run,id_eq]
    refine ⟨by omega,fun he => ?_⟩
    obtain ⟨A,u,hu⟩ := h.2 (by omega)
    obtain ⟨B,w,hw⟩ := g.2 (by omega)
    exact ⟨A*B,.mul u w,by rw [map_mul,hu,hw]⟩

theorem price_drop (hs : 4 ≤ s) (hv : ∀ i, s ≤ v i)
    (ht : eval v P < numDerangements s) (k : ℕ) :
    (∃ i < k, i ∈ costs (names v) id (eval v P)) ↔
      ∃ Q ∈ cheaper d k, eval v Q = eval v P := by
  constructor
  · rintro ⟨i,hi,e,h⟩
    obtain ⟨Q,u,g⟩ := (strip hs hv e).2 (h ▸ ht)
    exact ⟨Q,⟨i,hi,u⟩,g.trans h⟩
  rintro ⟨Q,⟨i,hi,u⟩,h⟩
  exact ⟨i,hi,h ▸ substitute v u⟩

theorem exceptional_locus (opt : IsLeast {i | Form i P} k) :
    ∃ B : Set (Poly d), B.Finite ∧ P ∉ B ∧
      ∀ (v : Fin d → ℕ) (s : ℕ), 4 ≤ s → (∀ i, s ≤ v i) →
        eval v P < numDerangements s →
        (IsLeast (costs (names v) id (eval v P)) k ↔
          ∀ Q ∈ B, eval v Q ≠ eval v P) := by
  refine ⟨cheaper d k,finite_cheaper d k,?_,?_⟩
  · rintro ⟨j,h,u⟩
    exact h.not_ge (opt.2 u)
  intro v s hs hv ht
  have g := price_drop hs hv ht k
  constructor
  · intro l Q u he
    obtain ⟨i,h,w⟩ := g.mpr ⟨Q,u,he⟩
    exact h.not_ge (l.2 w)
  intro h
  refine ⟨substitute v opt.1,?_⟩
  intro i hi
  by_contra! e
  obtain ⟨Q,q,f⟩ := g.mp ⟨i,e,hi⟩
  exact h Q q f

end ThreeFours.Quotient.Letters.Specialize
