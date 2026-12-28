import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
The endpoint calculation from §5 of TwoMoments.tex.
Real lifts are normalized by Int.fract at each move. We track the
integer carries explicitly. Logarithms in the paper have base two.
-/
namespace Knuth
open Finset
noncomputable section

abbrev Point := ℝ × ℝ

def move (c : ℝ) (p : Point) (y : ℝ) : Point :=
  (Int.fract (p.1 + y), Int.fract (p.2 + p.1 + c))

def cell (i : ℕ) (x : ℝ) : ℤ := ⌊(2 : ℝ)^i * x⌋

def label (i : ℕ) (p : Point) := (cell i p.1, cell i p.2)

def width (i : ℕ) : ℝ := ((2 : ℝ)^i)⁻¹

theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

theorem width_anti {i j : ℕ} (h : i ≤ j) : width j ≤ width i :=
  by simpa only [one_div, width] using one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^i) (pow_le_pow_right₀ (by norm_num) h)

theorem close_of_cell {i : ℕ} {x y : ℝ} (h : cell i x = cell i y) :
    |x - y| ≤ width i := by
  have hx := Int.floor_le ((2:ℝ)^i * x)
  have hy := Int.floor_le ((2:ℝ)^i * y)
  have hx' := Int.lt_floor_add_one ((2:ℝ)^i * x)
  have hy' := Int.lt_floor_add_one ((2:ℝ)^i * y)
  unfold cell at h
  rw [h] at hx hx'
  rw [width, ← one_div, le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos
    (by positivity : 0 < (2:ℝ)^i), ← abs_mul, abs_le]
  constructor <;> linarith

structure Trace where
  state : ℕ → Point
  inc : ℕ → ℝ

def Trace.Runs (w : Trace) (c : ℝ) (b : ℕ) : Prop :=
  ∀ j < b, w.state (j+1) = move c (w.state j) (w.inc j)

def Trace.shift (w : Trace) (a : ℕ) : Trace :=
  ⟨fun j => w.state (a+j), fun j => w.inc (a+j)⟩

theorem Trace.Runs.shift {w : Trace} {a b T : ℕ} {c : ℝ}
    (h : w.Runs c T) (hab : a+b ≤ T) : (w.shift a).Runs c b :=
  fun j hj => h (a+j) (by omega)

variable {w v : Trace} {b : ℕ} {c : ℝ}

theorem phase_sum (h : w.Runs c b) :
    ∃ z : ℤ, ∑ j ∈ range b, w.inc j = (w.state b).1 - (w.state 0).1 + z := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨z,hz⟩ := ih (fun j hj => h j (by omega))
    refine ⟨z + ⌊(w.state b).1 + w.inc b⌋, ?_⟩
    rw [sum_range_succ, hz, h b (by omega)]
    simp only [move, Int.fract, Int.cast_add]
    ring

/-- Subtracting a multiple of the first observation from the second
makes the coefficient of an arbitrary position p vanish. -/
theorem moment (h : w.Runs c b) (p : ℕ) :
    ∃ z : ℤ, ∑ j ∈ range b, ((j : ℝ) - p) * w.inc j =
      ((b : ℝ)-1-p) * (w.state b).1 + (1+(p:ℝ)) * (w.state 0).1 -
      (w.state b).2 + (w.state 0).2 + b*c + z := by
  induction b with
  | zero => exact ⟨0, by simp; ring⟩
  | succ b ih =>
    obtain ⟨z,hz⟩ := ih (fun j hj => h j (by omega))
    refine ⟨z + ((b:ℤ)-p)*⌊(w.state b).1 + w.inc b⌋ -
      ⌊(w.state b).2 + (w.state b).1 + c⌋, ?_⟩
    rw [sum_range_succ, hz, h b (by omega)]
    simp only [move, Int.fract, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    ring

private theorem unwrap {x y : ℝ} {z : ℤ}
    (h : x = y + z) (hx : |x| < 1/2) (hy : |y| < 1/2) : x = y := by
  by_cases hz : z = 0
  · simpa [hz] using h
  have hz' : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [abs_lt] at hx hy
  rcases le_abs.mp hz' with hh | hh <;> linarith

private theorem sum_bound {s : Finset ℕ} {f : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hs : s ⊆ range b) (hf : ∀ j ∈ s, |f j| ≤ d) :
    |∑ j ∈ s, f j| ≤ b*d := by
  calc
    _ ≤ ∑ j ∈ s, |f j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ s, d := sum_le_sum hf
    _ = s.card * d := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hs).trans_eq (card_range b)) hd

theorem moment_bound {i m p : ℕ} (hw : w.Runs c b) (hv : v.Runs c b)
    (hp : p < b)
    (h0 : label m (w.state 0) = label m (v.state 0))
    (hb : label m (w.state b) = label m (v.state b))
    (hi : ∀ j < b, cell i (w.inc j) = cell i (v.inc j))
    (small : (b:ℝ)*(b*width i) < 1/2) (fine : (2*(b:ℝ)+2)*width m < 1/2) :
    |∑ j ∈ range b, ((j:ℝ)-p) * (w.inc j - v.inc j)| ≤ (2*(b:ℝ)+2)*width m := by
  let A := ∑ j ∈ range b, ((j:ℝ)-p) * (w.inc j - v.inc j)
  let B := ((b:ℝ)-1-p)*((w.state b).1-(v.state b).1) +
    (1+(p:ℝ))*((w.state 0).1-(v.state 0).1) -
    ((w.state b).2-(v.state b).2) + ((w.state 0).2-(v.state 0).2)
  have hp' : (p:ℝ)+1 ≤ b := by exact_mod_cast hp
  have ha : |A| < 1/2 := by
    refine lt_of_le_of_lt (sum_bound (mul_nonneg (by positivity) (width_pos i).le)
      (Subset.refl _) ?_) small
    intro j hj
    have hj' : (j:ℝ) ≤ b := by exact_mod_cast (mem_range.mp hj).le
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j, Nat.cast_nonneg (α:=ℝ) p])) (close_of_cell (hi _ (mem_range.mp hj)))
      (abs_nonneg _) (by positivity)
  have hB : |B| ≤ (2*(b:ℝ)+2)*width m := by
    have hb1 := close_of_cell (congrArg Prod.fst hb : cell m _ = cell m _)
    have h01 := close_of_cell (congrArg Prod.fst h0 : cell m _ = cell m _)
    have hb2 := close_of_cell (congrArg Prod.snd hb : cell m _ = cell m _)
    have h02 := close_of_cell (congrArg Prod.snd h0 : cell m _ = cell m _)
    have mulb := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ (b:ℝ)-1-p by linarith)
    have mul0 := mul_le_mul_of_nonneg_left h01 (show 0 ≤ 1+(p:ℝ) by positivity)
    rw [← abs_of_nonneg (show 0 ≤ (b:ℝ)-1-p by linarith), ← abs_mul] at mulb
    rw [← abs_of_nonneg (show 0 ≤ 1+(p:ℝ) by positivity), ← abs_mul] at mul0
    simp only [abs_of_nonneg (show 0 ≤ (b:ℝ)-1-p by linarith),
      abs_of_nonneg (show 0 ≤ 1+(p:ℝ) by positivity)] at mulb mul0
    rw [abs_le] at mulb mul0 hb2 h02
    unfold B
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (width_pos m).le]
  obtain ⟨z,hz⟩ := moment hw p
  obtain ⟨t,ht⟩ := moment hv p
  have eq : A = B + ((z-t:ℤ):ℝ) := by
    unfold A B
    simp only [mul_sub, sum_sub_distrib]
    rw [hz, ht, Int.cast_sub]
    ring
  change |A| ≤ _
  rw [unwrap eq ha (lt_of_le_of_lt hB fine)]
  exact hB


/-- Reals in the permitted tail set cannot be arbitrarily close to
a dyadic boundary relative to the width of the corresponding cell. -/
def Margin (E : Set ℝ) (d : ℕ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ i, |x-y| < width (i+d) → cell (i+1) x = cell (i+1) y

/-- At each depth, at most one position in this block is exceptional. -/
def Isolated (w : Trace) (b : ℕ) (bad : ℝ → Prop) : Prop :=
  ∀ j < b, ∀ l < b, bad (w.inc j) → bad (w.inc l) → j = l

private theorem coef_le {p j : ℕ} (hj : j < b) (hp : p < b) : |(j:ℝ)-p| ≤ b := by
  rw [abs_le]
  have hj' : (j:ℝ) ≤ b := by exact_mod_cast hj.le
  have hp' : (p:ℝ) ≤ b := by exact_mod_cast hp.le
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j, Nat.cast_nonneg (α:=ℝ) p]

private theorem coef_ge {p j : ℕ} (hne : j ≠ p) : 1 ≤ |(j:ℝ)-p| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : (j:ℝ)+1 ≤ p := by exact_mod_cast h
    exact le_abs.mpr (Or.inr (by linarith))
  · have hh : (p:ℝ)+1 ≤ j := by exact_mod_cast h
    exact le_abs.mpr (Or.inl (by linarith))

theorem recover_bit {E : Set ℝ} {d i r m : ℕ} {bad : ℝ → Prop}
    (margin : Margin E d)
    (predict : ∀ x ∈ E, ∀ y ∈ E, cell i x = cell i y →
      ¬bad x → ¬bad y → cell (i+r) x = cell (i+r) y)
    (hw : w.Runs c b) (hv : v.Runs c b)
    (aw : ∀ j < b, w.inc j ∈ E) (av : ∀ j < b, v.inc j ∈ E)
    (iw : Isolated w b bad) (iv : Isolated v b bad)
    (h0 : label m (w.state 0) = label m (v.state 0))
    (hb : label m (w.state b) = label m (v.state b))
    (hi : ∀ j < b, cell i (w.inc j) = cell i (v.inc j))
    (small : (b:ℝ)*(b*width i) < 1/2) (fine : (2*(b:ℝ)+2)*width m < 1/2)
    (gap : (2*(b:ℝ)+2)*width m + b*(b*width (i+r)) < width (i+d)) :
    ∀ j < b, cell (i+1) (w.inc j) = cell (i+1) (v.inc j) := by
  intro t ht
  apply margin _ (aw _ ht) _ (av _ ht)
  let err := fun j => bad (w.inc j) ∨ bad (v.inc j)
  have ok : ∀ j < b, ¬err j → |w.inc j - v.inc j| ≤ width (i+r) :=
    fun j hj h => close_of_cell (predict _ (aw j hj) _ (av j hj) (hi j hj)
      (fun he => h (Or.inl he)) (fun he => h (Or.inr he)))
  have easy : width (i+r) < width (i+d) := by
    have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have h2 := le_mul_of_one_le_left (width_pos (i+r)).le h1
    have h3 := le_mul_of_one_le_left ((width_pos (i+r)).le.trans h2) h1
    exact (h2.trans h3).trans_lt ((le_add_of_nonneg_left
      (mul_nonneg (by positivity) (width_pos m).le)).trans_lt gap)
  by_cases ht' : err t
  swap
  · exact (ok t ht ht').trans_lt easy
  by_cases hex : ∃ p < b, p ≠ t
  swap
  · have he : b = 1 := by
      by_contra hn
      exact hex (if h : t = 0 then ⟨1,by omega,by omega⟩ else ⟨0,by omega,by omega⟩)
    subst b
    have hte : t = 0 := by omega
    subst t
    obtain ⟨x,hx⟩ := phase_sum hw
    obtain ⟨y,hy⟩ := phase_sum hv
    simp only [sum_range_one] at hx hy
    have h01 := close_of_cell (congrArg Prod.fst h0 : cell m _ = cell m _)
    have h11 := close_of_cell (congrArg Prod.fst hb : cell m _ = cell m _)
    have hdiff := close_of_cell (hi 0 ht)
    norm_num at small fine gap
    let B := ((w.state 1).1 - (v.state 1).1) - ((w.state 0).1 - (v.state 0).1)
    have hb' : |B| ≤ 2*width m := by
      unfold B
      rw [abs_le] at h01 h11 ⊢
      constructor <;> linarith
    have eq : w.inc 0 - v.inc 0 = B + ((x-y:ℤ):ℝ) := by
      unfold B
      rw [Int.cast_sub]
      linarith
    rw [unwrap eq (hdiff.trans_lt small) (by linarith [width_pos m])]
    linarith [width_pos m, width_pos (i+r)]
  obtain ⟨p,hp,hpt,hrest⟩ : ∃ p < b, p ≠ t ∧ ∀ j < b, j ≠ t → j ≠ p → ¬err j := by
    by_cases h : ∃ p < b, p ≠ t ∧ err p
    · obtain ⟨p,hp,hpt,he⟩ := h
      refine ⟨p,hp,hpt,fun j hj hjt hjp hj' => ?_⟩
      rcases ht' with a|a <;> rcases he with e|e <;> rcases hj' with f|f <;>
        first | exact hpt (iw p hp t ht e a) | exact hpt (iv p hp t ht e a)
              | exact hjt (iw j hj t ht f a) | exact hjt (iv j hj t ht f a)
              | exact hjp (iw j hj p hp f e) | exact hjp (iv j hj p hp f e)
    · obtain ⟨p,hp,hpt⟩ := hex
      exact ⟨p,hp,hpt,fun j hj hjt _ he => h ⟨j,hj,hjt,he⟩⟩
  let f := fun j : ℕ => ((j:ℝ)-p) * (w.inc j - v.inc j)
  have H : |∑ j ∈ range b, f j| ≤ (2*(b:ℝ)+2)*width m :=
    moment_bound hw hv hp h0 hb hi small fine
  have H' : |∑ j ∈ (range b).erase t, f j| ≤ b*(b*width (i+r)) := by
    refine sum_bound (mul_nonneg (by positivity) (width_pos _).le) (erase_subset _ _) ?_
    intro j hj
    obtain ⟨hjt,hj⟩ := mem_erase.mp hj
    have hjb := mem_range.mp hj
    by_cases hjp : j = p
    · subst j
      simpa [f] using mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (width_pos (i+r)).le
    unfold f
    rw [abs_mul]
    exact mul_le_mul (coef_le hjb hp) (ok j hjb (hrest j hjb hjt hjp)) (abs_nonneg _)
      (by positivity)
  have Ht : |f t| < width (i+d) := by
    rw [← sum_erase_add _ f (mem_range.mpr ht)] at H
    rw [abs_le] at H H'
    rw [abs_lt]
    constructor <;> linarith
  unfold f at Ht
  rw [abs_mul] at Ht
  exact (le_mul_of_one_le_left (abs_nonneg _) (coef_ge hpt.symm)).trans_lt Ht

end
end Knuth

