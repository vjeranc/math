import Proofs.Knuth.FromFour.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Sequences

/-! The double-log phases for the actual one-four reachability relation.
We work with all real lifts, so that values near 0 and 1 are handled by
translation by an integer before taking a limit. -/
namespace Knuth
open OMA.S_oeis_a242465 OMA.S_oeis_a242465.OneFour
open Real Set Filter
open scoped Topology
noncomputable section

def height (x : ℝ) := logb 2 (logb 2 x)
def tower (x : ℝ) := (2:ℝ)^((2:ℝ)^x)

def level (N : ℕ) : Set ℝ :=
  {t | ∃ m : ℕ, 1 < m ∧ Reachable m ∧ ∃ j : ℤ, (N:ℤ) ≤ j ∧ height m - j = t}

def phases : Set ℝ := ⋂ N : ℕ, closure (level N)

theorem phases_closed : IsClosed phases := isClosed_iInter fun _ => isClosed_closure

theorem phases_add {x : ℝ} (hx : x ∈ phases) (z : ℤ) : x + z ∈ phases := by
  refine mem_iInter.mpr fun N => Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨t,⟨m,hm,hr,j,hj,rfl⟩,ht⟩ :=
    Metric.mem_closure_iff.mp (mem_iInter.mp hx (N+z.natAbs)) ε hε
  refine ⟨height m - j + z,⟨m,hm,hr,j-z,by omega,by push_cast; ring⟩,?_⟩
  simpa only [dist_add_right] using ht

theorem phases_fract {x : ℝ} (hx : x ∈ phases) : Int.fract x ∈ phases := by
  simpa [Int.fract, sub_eq_add_neg] using phases_add hx (-⌊x⌋)

theorem phase_limit {m : ℕ → ℕ} {j : ℕ → ℤ} {x : ℝ}
    (hm : ∀ᶠ n in atTop, 1 < m n ∧ Reachable (m n))
    (hj : Tendsto j atTop atTop)
    (ht : Tendsto (fun n => height (m n) - (j n:ℝ)) atTop (𝓝 x)) :
    x ∈ phases := by
  refine mem_iInter.mpr fun N => isClosed_closure.mem_of_tendsto ht ?_
  filter_upwards [hm, hj.eventually (eventually_ge_atTop (N:ℤ))] with n hn hn'
  exact subset_closure ⟨m n,hn.1,hn.2,j n,hn',rfl⟩

theorem tower_cont : Continuous tower :=
  (continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp (continuous_const_rpow (by norm_num))

theorem tower_height {x : ℝ} (hx : 1 < x) : tower (height x) = x := by
  unfold tower height
  rw [rpow_logb (by norm_num) (by norm_num) (Real.logb_pos (by norm_num) hx),
    rpow_logb (by norm_num) (by norm_num) (by linarith)]

theorem tower_add (x : ℝ) (j : ℕ) : tower (x+j) = tower x ^ (2^j : ℕ) := by
  unfold tower
  rw [rpow_add (by norm_num), rpow_natCast, ← rpow_mul_natCast (by norm_num)]
  push_cast
  rfl

theorem raw_bounds {m j : ℕ} (hm : 1 < m) :
    (root m j : ℝ) ≤ tower (height m - j) ∧ tower (height m - j) < (root m j : ℝ)+1 := by
  have he : tower (height m - j) ^ (2^j:ℕ) = m := by
    rw [← tower_add, sub_add_cancel, tower_height (by exact_mod_cast hm)]
  obtain ⟨lo,hi⟩ := root_bounds m j
  have hpos : 0 ≤ tower (height m - j) := by unfold tower; positivity
  constructor
  · by_contra! h
    have hh := pow_lt_pow_left₀ h hpos (by positivity : (2^j:ℕ) ≠ 0)
    rw [he] at hh
    exact (not_lt_of_ge (by exact_mod_cast lo)) hh
  · by_contra! h
    have hh := pow_le_pow_left₀ (by positivity) h (2^j:ℕ)
    rw [he] at hh
    exact (not_lt_of_ge hh) (by exact_mod_cast hi)

/-- Turn a limiting phase into a reachable integer in any prescribed
open neighborhood of the unfloored target, allowing for the final floor. -/
theorem approximate {x a b : ℝ} (hx : x ∈ phases) (k : ℕ)
    (ha : a < tower (x+k)) (hb : tower (x+k) < b) :
    ∃ q : ℕ, Reachable q ∧ a < (q:ℝ)+1 ∧ (q:ℝ) < b := by
  have hc : Continuous (fun t : ℝ => tower (t+k)) := tower_cont.comp
    (continuous_id.add continuous_const)
  have hopen := (isOpen_Ioo (a:=a) (b:=b)).preimage (f:=fun t : ℝ => tower (t+k)) hc
  obtain ⟨t,ht,ht'⟩ := mem_closure_iff.mp (mem_iInter.mp hx k)
    _ hopen (show tower (x+k) ∈ Ioo a b from ⟨ha,hb⟩)
  obtain ⟨m,hm,hr,j,hj,rfl⟩ := ht'
  change tower (height m - (j:ℝ) + k) ∈ Ioo a b at ht
  let r := (j-k).toNat
  have he : height m - (j:ℝ) + k = height m - r := by
    have h : (r:ℤ) = j-k := by unfold r; omega
    rw [← Int.cast_natCast r, h]
    push_cast
    ring
  rw [he] at ht
  obtain ⟨lo,hi⟩ := raw_bounds (j:=r) hm
  exact ⟨root m r,reach_root hr r,ht.1.trans hi,lo.trans_lt ht.2⟩

theorem target_of_phase {n : ℕ} (hn : 1 < n)
    (h : height (n + (1:ℝ)/2) ∈ phases) : Reachable n := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have he : tower (height (n+(1:ℝ)/2) + (↑(0:ℕ):ℝ)) = n + (1:ℝ)/2 := by
    rw [Nat.cast_zero, add_zero, tower_height (by linarith)]
  obtain ⟨q,hq,h₁,h₂⟩ := approximate (a:=n) (b:=(n:ℝ)+1) h 0
    (by rw [he]; linarith) (by rw [he]; linarith)
  have h₃ : n < q+1 := by exact_mod_cast h₁
  have h₄ : q < n+1 := by exact_mod_cast h₂
  rwa [show n = q by omega]

/-- Exactly the reachability conclusion of the Left to Solve problem
conditional on fullness of the phase set. -/
theorem universal_of_full (full : phases = Set.univ) :
    ∀ n : ℕ, 0 < n → Reachable (n:ℝ) := by
  intro n hn
  by_cases h : 1 < n
  · exact target_of_phase h (by rw [full]; trivial)
  have h₄ : Reachable (4:ℕ) := by simpa using Reachable.four
  have h₁ : Reachable (1:ℕ) := reach_band (k:=2) h₄ (by decide) (by decide)
  rwa [show n = 1 by omega]

end
end Knuth
