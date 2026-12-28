import Math.Knuth.Avoid
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

namespace Knuth
open Finset
noncomputable section

/-- Admissibility for the first T moves. We require isolation even for
unaligned blocks. This makes the induction adjoining one move local. -/
structure Path (P : Set Point) (E : Set ℝ) (c : ℝ) (W : Dictionaries)
    (l K T : ℕ) (w : Trace) : Prop where
  runs : w.Runs c T
  states : ∀ t ≤ T, w.state t ∈ P
  incs : ∀ t < T, w.inc t ∈ E
  avoid : ∀ k, l ≤ k → k < K → ∀ i, depth k ≤ i → i < depth (k+1) →
    ∀ a t, a < t → t < T → t < a + block k →
      errorAt W k i (w.inc a) → ¬errorAt W k i (w.inc t)

def Agree (w v : Trace) (T m : ℕ) := ∀ j < T, cell m (w.inc j) = cell m (v.inc j)

def past (w : Trace) (T : ℕ) (j : ℕ) := w.inc (T-1-j)

def extend (w : Trace) (c : ℝ) (T : ℕ) (y : ℝ) : Trace :=
  ⟨fun j => if j = T+1 then move c (w.state T) y else w.state j,
   fun j => if j = T then y else w.inc j⟩

variable {E : Set ℝ} {P : Set Point} {c : ℝ} {W : Dictionaries}
  {l K T k i M d : ℕ} {w v : Trace}

theorem Path.extendPath (h : Path P E c W l K T w) {y : ℝ}
    (hy : y ∈ E) (hp : move c (w.state T) y ∈ P)
    (hgood : Compatible W l K (past w T) y) :
    Path P E c W l K (T+1) (extend w c T y) where
  runs := by
    intro j hj
    by_cases he : j = T
    · subst j; simp [extend]
    · simp [extend, he, show j ≠ T+1 by omega, h.runs j (by omega)]
  states := by
    intro j hj
    by_cases he : j = T+1
    · simpa [extend,he]
    simpa [extend, he] using h.states j (by omega)
  incs := by
    intro j hj
    by_cases he : j = T
    · simpa [extend, he]
    simpa [extend, he] using h.incs j (by omega)
  avoid := by
    intro k hk hk' i hi hi' a t hat ht hb
    by_cases he : t = T
    · subst t
      have hh := hgood k hk hk' i hi hi' (T-1-a) (by omega)
      simpa [extend, past, show a ≠ T by omega, show T-1-(T-1-a)=a by omega] using hh
    simpa [extend, he, show a ≠ T by omega] using h.avoid k hk hk' i hi hi' a t hat (by omega) hb

theorem Path.isolated (h : Path P E c W l K T w) (hk : l ≤ k) (hk' : k < K)
    (hi : depth k ≤ i) (hi' : i < depth (k+1)) {a : ℕ} (ha : a+block k ≤ T) :
    Isolated (w.shift a) (block k) (errorAt W k i) := by
  intro t ht j hj et ej
  rcases lt_trichotomy t j with hlt | he | hgt
  · exact (h.avoid k hk hk' i hi hi' (a+t) (a+j) (by omega) (by omega)
      (by omega) et ej).elim
  · exact he
  · exact (h.avoid k hk hk' i hi hi' (a+j) (a+t) (by omega) (by omega)
      (by omega) ej et).elim

/-- M different choices at every node give M^T prefix-distinct paths. -/
theorem branching (start : P.Nonempty) (inv : Invariant E) (av : Available P E c)
    (hl : Large d l) (hw : ∀ k, l ≤ k → k < K → light W k)
    (hm : 0 < M) (sep : Separated E (2*M) (depth K)) (T : ℕ) :
    ∃ f : Fin (M^T) → Trace, (∀ a, Path P E c W l K T (f a)) ∧
      ∀ a b, Agree (f a) (f b) T (depth K) → a = b := by
  induction T with
  | zero =>
    obtain ⟨p,hp⟩ := start
    refine ⟨fun _ => ⟨fun _ => p, fun _ => 0⟩,fun _ => ⟨?_,fun _ _ => hp,?_,?_⟩,?_⟩
    · intro j hj; omega
    · intro j hj; omega
    · intro k _ _ i _ _ a t hat ht; omega
    · intro a b _
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      change a.val < 1 at ha
      change b.val < 1 at hb
      omega
  | succ T ih =>
    obtain ⟨f,hf,hsep⟩ := ih
    have H (a : Fin (M^T)) := choices inv av hl hw hm sep ((hf a).states T le_rfl) (past (f a) T)
    choose g inj hg using H
    let e : Fin (M^(T+1)) ≃ Fin (M^T) × Fin M :=
      Fintype.equivOfCardEq (by simp [pow_succ])
    refine ⟨fun a => extend (f (e a).1) c T (g (e a).1 (e a).2),?_,?_⟩
    · intro a
      obtain ⟨ha,hb,hc⟩ := hg (e a).1 (e a).2
      exact (hf _).extendPath ha hb hc
    intro a b hab
    have he : (e a).1 = (e b).1 := by
      apply hsep
      intro j hj
      simpa [extend, hj.ne] using hab j (by omega)
    apply e.injective
    refine Prod.ext he (inj (e b).1 ?_)
    simpa [extend, he] using hab T (by omega)

end
end Knuth

