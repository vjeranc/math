import Proofs.Knuth.FromFour.Secants
import Math.Knuth.Progressions

/-!
Coloring lemma for cancelling the lower order Taylor terms.
Work with real numbers, remembering the integers discarded by the colors.
-/
namespace Knuth
open Real Filter Finset
open scoped Topology
noncomputable section

def term (b : ℝ) (c : ℕ → ℝ) (d n m j : ℕ) :=
  c j * (b^n)^d / (b^(n+m))^j

private theorem reindex {b : ℝ} (hb : 0 < b) (c : ℕ → ℝ) {d j n m w : ℕ}
    (hj : j ≤ d) (hw : w ≤ n) (eq : (d-j)*w = j*m) :
    term b c d n m j = c j * b^((d-j)*(n-w)) := by
  unfold term
  rw [← pow_mul,← pow_mul,div_eq_iff (by positivity),mul_assoc, ← pow_add]
  have h : (d-j)*(n-w)+(n+m)*j = n*d := by
    have hu := congrArg (fun x => (d-j)*x) (Nat.sub_add_cancel hw)
    have hv := congrArg (fun x => n*x) (Nat.sub_add_cancel hj)
    simp only [mul_add,eq] at hu hv
    nlinarith
  rw [h]

private def color (r : ℕ) (x : ℝ) : Fin (2^r) :=
  ⟨(cell r (Int.fract x)).toNat,by
    have hh := Int.floor_le ((2:ℝ)^r*Int.fract x)
    have h₀ : (↑(cell r (Int.fract x)):ℝ) < ((2:ℝ)^r) :=
      lt_of_le_of_lt hh (by simpa using
        mul_lt_mul_of_pos_left (Int.fract_lt_one x) (show (0:ℝ)<2^r by positivity))
    have h₁ : cell r (Int.fract x) < (2:ℤ)^r := by exact_mod_cast h₀
    have h₂ : cell r (Int.fract x) < (↑(2^r:ℕ):ℤ) := by simpa using h₁
    have h₃ : 0 < (2:ℕ)^r := by positivity
    omega⟩

private theorem close_color {x y : ℝ} {r : ℕ} (h : color r x = color r y) :
    |Int.fract x - Int.fract y| ≤ width r := by
  apply close_of_cell
  have hh : (cell r (Int.fract x)).toNat = (cell r (Int.fract y)).toNat := congrArg Fin.val h
  have h₀ (z : ℝ) : 0 ≤ cell r (Int.fract z) :=
    Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Int.fract_nonneg _))
  have := h₀ x
  have := h₀ y
  omega

theorem cancel_low {b : ℝ} (hb : 0 < b) (c : ℕ → ℝ) (d r : ℕ) :
    ∃ n m : ℕ, r ≤ n ∧ r ≤ m ∧ ∀ j < d,
      |Int.fract (term b c d n 0 j) - Int.fract (term b c d n m j)| ≤ width r := by
  let Q := d.factorial
  let L := d * Q
  let C := fun (i : ℕ) (j : Fin d) => color r (c j * b^((d-j.val)*i))
  obtain ⟨a,h,ha,_,hh,_,_,hp⟩ := progression C L (r+1) (by omega)
  let n := a+L*h
  let m := Q*h
  have hQ : 0 < Q := Nat.factorial_pos _
  refine ⟨n,m,by unfold n; omega, le_trans (by omega : r ≤ h) (Nat.le_mul_of_pos_left _ hQ),?_⟩
  intro j hj
  let l := j*Q/(d-j)
  have hl : l ≤ L := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ hj.le)
  have hn : l*h ≤ n := (Nat.mul_le_mul_right _ hl).trans (Nat.le_add_left _ _)
  have he : (d-j)*(l*h) = j*m := by
    have hd : (d-j) ∣ Q := Nat.dvd_factorial (by omega) (by omega)
    rw [← mul_assoc, show (d-j)*l = j*Q from Nat.mul_div_cancel' (dvd_mul_of_dvd_right hd j)]
    unfold m
    ring
  rw [reindex hb c hj.le (Nat.zero_le n) (by simp), Nat.sub_zero,
    reindex hb c hj.le hn he]
  apply close_color
  have hz : n-l*h = a+(L-l)*h := by
    unfold n
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right h hl
    omega
  rw [hz]
  exact congrFun ((hp L le_rfl).trans (hp (L-l) (Nat.sub_le L l)).symm) ⟨j,hj⟩

theorem cancelling_sequences {b : ℝ} (hb : 0 < b) (c : ℕ → ℝ) (d : ℕ) :
    ∃ (n m : ℕ → ℕ) (z : ℕ → ℤ), Tendsto n atTop atTop ∧ Tendsto m atTop atTop ∧
      Tendsto (fun r => (∑ j ∈ range d, term b c d (n r) 0 j) -
        (∑ j ∈ range d, term b c d (n r) (m r) j) - z r) atTop (𝓝 0) := by
  choose n m hn hm he using cancel_low hb c d
  let u := fun r j => term b c d (n r) 0 j
  let v := fun r j => term b c d (n r) (m r) j
  let z := fun r => ∑ j ∈ range d, (⌊u r j⌋ - ⌊v r j⌋)
  refine ⟨n,m,z,tendsto_atTop_mono hn tendsto_id,tendsto_atTop_mono hm tendsto_id,?_⟩
  have hwidth : Tendsto width atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  have h (j : ℕ) (hj : j ∈ range d) :
      Tendsto (fun r => Int.fract (u r j) - Int.fract (v r j)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwidth
      (fun _ => dist_nonneg) (fun r => ?_)
    rw [Real.dist_eq,sub_zero]
    exact he _ _ (mem_range.mp hj)
  have hh := tendsto_finsetSum (range d) h
  simp only [sum_const_zero] at hh
  refine hh.congr fun r => ?_
  unfold z
  push_cast
  simp only [Int.fract,sum_sub_distrib,u,v]
  ring

end
end Knuth
