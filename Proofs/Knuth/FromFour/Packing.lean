import Proofs.Knuth.FromFour.Zoom

/-! Transfer the sparse phase count to both projections used by the
finite argument. Three phase labels and a residue modulo 16 suffice. -/
namespace Knuth
open Real Set
noncomputable section

/-- A bound on the number of cells meeting the phase set in [0, 6]. -/
def PrefixBound : Prop := ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ s : Finset ℤ,
  (Nat.log 2 s.card)^32 ≤ m ∧ ∀ x ∈ phases ∩ Icc 0 6, cell m x ∈ s

private theorem scale_log : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem scale_range {x s : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hs : s ∈ Ico (0:ℝ) 1) :
    1/2 ≤ exp₂ (s+x+offset) ∧ exp₂ (s+x+offset) ≤ 4 := by
  have h₁ : 1 ≤ exp₂ (s+x) := Real.one_le_rpow (by norm_num) (add_nonneg hs.1 hx.1)
  have h₂ : exp₂ (s+x) ≤ 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by push_cast; linarith [hs.2,hx.2] : s+x ≤ (2:ℕ))
    rw [Real.rpow_natCast] at hh
    norm_num at hh
    exact hh
  rw [eadd, show exp₂ offset = log 2 from
    Real.rpow_logb (by norm_num) (by norm_num) (Real.log_pos (by norm_num))]
  constructor <;> nlinarith [scale_log.1,scale_log.2]

private theorem inverse_gap {a b : ℝ} (hb : 1/2 ≤ exp₂ b) :
    a - b ≤ 4 * |exp₂ a - exp₂ b| := by
  by_cases hab : a ≤ b
  · linarith [abs_nonneg (exp₂ a-exp₂ b)]
  have he := log_le_sub_one_of_pos (div_pos (ep a) (ep b))
  rw [log_div (ep a).ne' (ep b).ne', show log (exp₂ a) = a*log 2 from log_rpow
    (by norm_num) _,show log (exp₂ b) = b*log 2 from log_rpow (by norm_num) _] at he
  have h₁ : (a-b)/2 + 1 ≤ exp₂ a / exp₂ b := by nlinarith [scale_log.1]
  rw [le_div_iff₀ (ep b)] at h₁
  nlinarith [le_abs_self (exp₂ a - exp₂ b)]

private theorem residue_eq {x y : ℝ} {m : ℕ}
    (h : |x-y| ≤ 9 * width m) (hr : cell m x % 16 = cell m y % 16) :
    cell m x = cell m y := by
  rw [width, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm,
    ← abs_of_pos (by positivity : 0 < (2:ℝ)^m), ← abs_mul, abs_le] at h
  have hh : (↑(cell m x):ℝ) < (↑(cell m y):ℝ) + 10 ∧
      (↑(cell m y):ℝ) < (↑(cell m x):ℝ) + 10 := by
    unfold cell
    constructor <;> linarith [Int.floor_le ((2:ℝ)^m*x), Int.lt_floor_add_one ((2:ℝ)^m*x),
      Int.floor_le ((2:ℝ)^m*y), Int.lt_floor_add_one ((2:ℝ)^m*y)]
  have h₁ : cell m x < cell m y + 10 := by exact_mod_cast hh.1
  have h₂ : cell m y < cell m x + 10 := by exact_mod_cast hh.2
  omega

private theorem key_count {α β : Type} [Inhabited β] [DecidableEq β] (S : Set α)
    (view : α → β) (keys : Finset (ℤ × ℤ × ℤ × ℤ))
    (key : α → ℤ × ℤ × ℤ × ℤ → Prop)
    (existsKey : ∀ x ∈ S, ∃ i ∈ keys, key x i)
    (unique : ∀ x ∈ S, ∀ y ∈ S, ∀ i, key x i → key y i → view x = view y) :
    ∃ s : Finset β, s.card ≤ keys.card ∧ ∀ x ∈ S, view x ∈ s := by
  classical
  let f := fun i => if h : ∃ x ∈ S, key x i then view h.choose else default
  refine ⟨keys.image f, Finset.card_image_le,fun x hx => ?_⟩
  obtain ⟨i,hi,he⟩ := existsKey x hx
  refine Finset.mem_image.mpr ⟨i,hi,?_⟩
  have h : ∃ x ∈ S, key x i := ⟨x,hx,he⟩
  simp only [f,dite_eq_left h]
  exact unique _ h.choose_spec.1 x hx i h.choose_spec.2 he

private def keys (s : Finset ℤ) := s ×ˢ s ×ˢ s ×ˢ (Finset.Ico (0:ℤ) 16)

private theorem budget {m : ℕ} {s : Finset ℤ} (hm : 100^16 ≤ m)
    (hs : (Nat.log 2 s.card)^32 ≤ m) {n : ℕ} (hn : n ≤ (keys s).card) :
    (Nat.log 2 n)^16 ≤ m := by
  let a := Nat.log 2 s.card
  have hpow : s.card ≤ 2^(a+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.card).le
  have h : n ≤ 2^(3*a+7) := by
    refine hn.trans ?_
    unfold keys
    rw [Finset.card_product, Finset.card_product, Finset.card_product,
      show (Finset.Ico (0:ℤ) 16).card = 16 by decide]
    calc
      _ ≤ 2^(a+1) * (2^(a+1) * (2^(a+1) * 16)) := by gcongr
      _ = _ := by ring
  have hl := (Nat.log_mono_right (b:=2) h).trans_eq (Nat.log_pow (by decide) _)
  by_cases ha : a < 10
  · exact (Nat.pow_le_pow_left (by omega : Nat.log 2 n ≤ 100) 16).trans hm
  have ha' : 3*a+7 ≤ a^2 := by nlinarith
  apply (Nat.pow_le_pow_left (hl.trans ha') 16).trans
  rw [← pow_mul]
  exact hs


private theorem residues (a : ℤ) : a % 16 ∈ Finset.Ico (0:ℤ) 16 :=
  Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩

private def stateKey (m : ℕ) (p : Point) (k : ℤ × ℤ × ℤ × ℤ) :=
  ∃ u v : ℝ, v-u = exp₂ (p.2+p.1+offset) ∧
    (cell m p.1,cell m u,cell m v,cell m p.2 % 16) = k

theorem states_sparse (pb : PrefixBound) : Sparse states label := by
  obtain ⟨N,hN⟩ := pb
  refine ⟨max N (100^16),fun m hm => ?_⟩
  obtain ⟨s,hs,hc⟩ := hN m (by omega)
  suffices hh : ∃ t : Finset (ℤ × ℤ), t.card ≤ (keys s).card ∧
      ∀ p ∈ states, label m p ∈ t by
    obtain ⟨t,ht,hu⟩ := hh
    exact ⟨t,budget (by omega) hs ht,hu⟩
  apply key_count states (label m) (keys s) (stateKey m)
  · rintro ⟨x,r⟩ ⟨hx,hr,h⟩
    change x ∈ Ico (0:ℝ) 1 at hx
    change r ∈ Ico (0:ℝ) 1 at hr
    change Tangent x r at h
    obtain ⟨a,ha,h₁,h₂⟩ := h.pair 0
    simp only [pow_zero,div_one] at h₂
    have hu := h₁.2 0
    have hv := h₂.2 0
    simp only [pow_zero, one_mul] at hu hv
    let u := x+a
    let v := x+(a+exp₂ (r+x+offset))
    have h₃ := scale_range hx hr
    have tx := hc x ⟨h.base,hx.1,by linarith [hx.2]⟩
    have tu := hc u ⟨hu, by unfold u; linarith [hx.1,ha.1], by unfold u; linarith [hx.2,ha.2]⟩
    have tv := hc v ⟨hv,by unfold v; linarith [hx.1,ha.1],by unfold v; linarith [hx.2,ha.2]⟩
    refine ⟨(cell m x,cell m u,cell m v,cell m r % 16), Finset.mem_product.mpr
      ⟨tx, Finset.mem_product.mpr ⟨tu,Finset.mem_product.mpr ⟨tv,residues _⟩⟩⟩,
      u,v,?_,rfl⟩
    dsimp [v,u]
    ring
  · intro p hp q hq k h₁ h₂
    obtain ⟨u,v,he,rfl⟩ := h₁
    obtain ⟨u',v',he',hh⟩ := h₂
    simp only [Prod.mk.injEq] at hh
    obtain ⟨e₁,e₂,e₃,e₄⟩ := hh
    refine Prod.ext e₁.symm (residue_eq ?_ e₄.symm)
    have h := close_of_cell e₁
    have hu := close_of_cell e₂
    have hv := close_of_cell e₃
    rw [abs_le] at h hu hv
    have hgap : |exp₂ (p.2+p.1+offset) - exp₂ (q.2+q.1+offset)| ≤ 2*width m := by
      rw [← he, ← he',abs_le]
      constructor <;> linarith
    have hr := inverse_gap (a:=p.2+p.1+offset) (scale_range hq.1 hq.2.1).1
    have hl := inverse_gap (a:=q.2+q.1+offset) (scale_range hp.1 hp.2.1).1
    rw [abs_sub_comm] at hl
    rw [abs_le]
    constructor <;> linarith

private def incKey (m : ℕ) (w : ℝ) (k : ℤ × ℤ × ℤ × ℤ) :=
  ∃ x : ℝ, (cell m x,cell m (x+w),cell m x,cell m w % 16) = k

theorem increments_sparse (pb : PrefixBound) : Sparse increments cell := by
  obtain ⟨N,hN⟩ := pb
  refine ⟨max N (100^16),fun m hm => ?_⟩
  obtain ⟨s,hs,hc⟩ := hN m (by omega)
  suffices hh : ∃ t : Finset ℤ, t.card ≤ (keys s).card ∧
      ∀ w ∈ increments, cell m w ∈ t by
    obtain ⟨t,ht,hu⟩ := hh
    exact ⟨t,budget (by omega) hs ht,hu⟩
  apply key_count increments (cell m) (keys s) (incKey m)
  · intro w hw
    obtain ⟨x,hx,hb,hf⟩ := limits_fiber hw.2
    have hh := hf 0
    rw [pow_zero,one_mul] at hh
    have tx := hc x ⟨hb,hx.1,by linarith [hx.2]⟩
    have ty := hc (x+w) ⟨hh,add_nonneg hx.1 hw.1.1,by linarith [hx.2,hw.1.2]⟩
    exact ⟨_,Finset.mem_product.mpr
      ⟨tx, Finset.mem_product.mpr ⟨ty,Finset.mem_product.mpr ⟨tx,residues _⟩⟩⟩,x,rfl⟩
  · intro w _ w' _ k h₁ h₂
    obtain ⟨x,rfl⟩ := h₁
    obtain ⟨y,hh⟩ := h₂
    simp only [Prod.mk.injEq] at hh
    obtain ⟨e₁,e₂,_,e₃⟩ := hh
    apply residue_eq _ e₃.symm
    have h := close_of_cell e₁
    have h' := close_of_cell e₂
    rw [abs_le] at h h' ⊢
    constructor <;> linarith [width_pos m]

theorem phase_contradiction (inf : (phases ∩ Icc 0 1).Infinite)
    (pb : PrefixBound) (nr : NoRay) : False :=
  no_sparse_walk (states_nonempty inf) transport compact_increments (unit_increments nr)
    (aperiodic nr) invariant_increments (increments_sparse pb) (states_sparse pb)

end
end Knuth
