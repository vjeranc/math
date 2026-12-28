import Proofs.Knuth.FromFour.Viable

/-! Endpoint constraints in a product of dyadic grids. The endpoint
may use any real representatives of the prescribed cells. -/
namespace Knuth.Box
open Finset Filter
noncomputable section
open Classical

abbrev Family (r : ℕ) := Fin r → Set ℝ
abbrev Word (r : ℕ) := Fin r → ℤ

variable {r n j : ℕ} {a x : ℝ} {U : Family r}

def rect (U : Family r) (n : ℕ) := Fintype.piFinset (fun i => grid (U i) n)

def admits (x : ℝ) (n : ℕ) (w : Word r) : Prop :=
  ∃ y : Fin r → ℝ, (∀ i, cell n (y i) = w i) ∧ x + ∑ i, y i ∈ phases

def routes (x : ℝ) (U : Family r) (n : ℕ) := (rect U n).filter (admits x n)

theorem rect_card (U : Family r) (n : ℕ) :
    (rect U n).card = ∏ i, (grid (U i) n).card := Fintype.card_piFinset _

theorem mem_route {w : Word r} : w ∈ routes x U n ↔
    (∀ i, w i ∈ grid (U i) n) ∧ admits x n w := by
  rw [routes,mem_filter,rect,Fintype.mem_piFinset]

theorem live_phase (ha : live a x) : x ∈ phases := by
  obtain ⟨y,hy⟩ := rich_ne ha.2 (branch_unit _)
  exact hy.2.1

theorem prepend {y : ℝ} {u : Word r} (hy : y ∈ next a x)
    (hu : u ∈ routes (Int.fract (x+y)) (fun _ => pool) n) :
    Fin.cons (α:=fun _ => ℤ) (cell n y) u ∈
      routes x (fun _ : Fin (r+1) => pool) n := by
  obtain ⟨hm,z,hz,hp⟩ := mem_route.mp hu
  refine mem_route.mpr ⟨?_,Fin.cons (α:=fun _ => ℝ) y z,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact entry pool_unit (into_pool hy.1) n
    | succ i => exact hm i
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact hz i
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    convert phases_add hp ⌊x+y⌋ using 1
    unfold Int.fract
    ring

/-- All path lengths give a product lower bound. No uniformity of
the choices in the preceding path is necessary. -/
theorem many_routes (ha : 1 < a) (hx : live a x) (n r : ℕ) :
    (a^n/16)^r ≤ (routes x (fun _ : Fin r => pool) n).card := by
  have hp := zero_lt_one.trans ha
  induction r generalizing x with
  | zero =>
    rw [pow_zero]
    have hn : (routes x (fun _ : Fin 0 => pool) n).Nonempty :=
      ⟨fun _ => 0,mem_route.mpr ⟨fun i => Fin.elim0 i,fun _ => 0,fun i => Fin.elim0 i,
        by simpa using live_phase hx⟩⟩
    exact_mod_cast (show 1 ≤ (routes x (fun _ : Fin 0 => pool) n).card from card_pos.mpr hn)
  | succ r ih =>
    let W := grid (next a x) n
    let V := routes x (fun _ : Fin (r+1) => pool) n
    let f := fun u : Word (r+1) => u 0
    have H (k : ℤ) (hk : k ∈ W) :
        (a^n/16)^r ≤ (V.filter (fun u => f u = k)).card := by
      obtain ⟨y,hy,he⟩ := (mem_grid (S:=next a x) (fun _ h => h.1.1)).mp hk
      apply (ih hy.2).trans
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn (fun u => Fin.cons (α:=fun _ => ℤ) (cell n y) u)
      · exact fun u hu => mem_filter.mpr ⟨prepend hy hu,he⟩
      intro u _ v _ h
      exact funext fun i => congrFun h i.succ
    rw [pow_succ',show (routes x (fun _ : Fin (r+1) => pool) n) = V from rfl]
    calc
      _ ≤ (W.card:ℝ) * (a^n/16)^r := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_iff₀ (by norm_num),mul_comm]
        exact next_bound ha hx n
      _ = ∑ _k ∈ W, (a^n/16)^r := by simp
      _ ≤ ∑ k ∈ W, ((V.filter (fun u => f u = k)).card:ℝ) := sum_le_sum H
      _ ≤ V.card := by
        rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
        exact Nat.cast_le.mpr (card_filter_le _ _)

def slice (S : Set ℝ) (j : ℕ) (k : ℤ) := S ∩ {y | cell j y = k}

def cut (U : Family r) (j : ℕ) (v : Word r) : Family r := fun i => slice (U i) j (v i)

theorem unit_slice {S : Set ℝ} (hs : UnitSet S) (j : ℕ) (k : ℤ) : UnitSet (slice S j k) :=
  fun _ h => hs h.1

theorem partition_mass {S : Set ℝ} (hs : UnitSet S) (hj : j ≤ n) :
    ∑ k ∈ grid S j, (grid (slice S j k) n).card ≤ (grid S n).card := by
  rw [← card_biUnion]
  · apply card_le_card
    intro k hk
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hk
    obtain ⟨x,hx,rfl⟩ := (mem_grid (unit_slice hs _ _)).mp hl
    exact entry hs hx.1 _
  intro k _ l _ hkl
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨x,hx,rfl⟩ := (mem_grid (unit_slice hs _ _)).mp hu
  obtain ⟨y,hy,he⟩ := (mem_grid (unit_slice hs _ _)).mp hv
  exact hkl (hx.2.symm.trans ((cell_mono he.symm hj).trans hy.2))

theorem routes_sub (hs : ∀ i, UnitSet (U i)) (hj : j ≤ n) (x : ℝ) :
    (routes x U n).card ≤ ∑ v ∈ routes x U j, (routes x (cut U j v) n).card := by
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro w hw
  obtain ⟨hm,y,hy,hp⟩ := mem_route.mp hw
  have h (i : Fin r) : ∃ t ∈ U i, cell n t = w i := (mem_grid (hs i)).mp (hm i)
  choose t ht he using h
  let v : Word r := fun i => cell j (t i)
  refine mem_biUnion.mpr ⟨v,mem_route.mpr ⟨fun i => entry (hs i) (ht i) _,y,
    fun i => cell_mono ((hy i).trans (he i).symm) hj,hp⟩,mem_route.mpr ⟨?_,y,hy,hp⟩⟩
  exact fun i => (mem_grid (unit_slice (hs i) j (v i))).mpr ⟨t i,⟨ht i,rfl⟩,he i⟩

end
end Knuth.Box
