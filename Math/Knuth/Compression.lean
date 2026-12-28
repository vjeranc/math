import Math.Knuth.Paths

/-! Charge the two endpoints once per block at each scale. -/
namespace Knuth
open Finset
noncomputable section

variable {E : Set ℝ} {P : Set Point} {c : ℝ} {W : Dictionaries}
  {l K T k i M d : ℕ} {w v : Trace}

def EndpointMatch (w v : Trace) (T k : ℕ) :=
  ∀ a < T / block k, let t := a * block k
    label (precision k) (w.state t) = label (precision k) (v.state t) ∧
    label (precision k) (w.state (t+block k)) = label (precision k) (v.state (t+block k))

theorem refine_block (margin : Margin E d) (inv : Invariant E)
    (hw : Path P E c W l K T w) (hv : Path P E c W l K T v)
    (cov : Covers E (depth k + size k) (W k)) (hl : Large d k) (hk : l ≤ k) (hk' : k < K)
    (hs : depth k ≤ i) (hs' : i < depth (k+1))
    (hprev : Agree w v T i) {a : ℕ} (ha : a+block k ≤ T)
    (h₁ : label (precision k) (w.state a) = label (precision k) (v.state a))
    (h₂ : label (precision k) (w.state (a+block k)) = label (precision k) (v.state (a+block k))) :
    Agree (w.shift a) (v.shift a) (block k) (i+1) := by
  obtain ⟨small,fine,gap⟩ := resolution hl hs hs'
  exact recover_bit margin (fun _ hx _ hy => prediction inv cov hs hx hy)
    (hw.runs.shift ha) (hv.runs.shift ha) (fun j hj => hw.incs (a+j) (by omega))
    (fun j hj => hv.incs (a+j) (by omega)) (hw.isolated hk hk' hs hs' ha)
    (hv.isolated hk hk' hs hs' ha) h₁ h₂ (fun j hj => hprev (a+j) (by omega))
    small fine gap

theorem block_bounds {a : ℕ} (h : a < T / block k) : a * block k + block k ≤ T := by
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self T (block k))

theorem refine_scale (margin : Margin E d) (inv : Invariant E)
    (hw : Path P E c W l K T w) (hv : Path P E c W l K T v)
    (cov : Covers E (depth k + size k) (W k)) (hl : Large d k) (hk : l ≤ k) (hk' : k < K)
    (div : block k ∣ T) (hprev : Agree w v T (depth k)) (he : EndpointMatch w v T k) :
    Agree w v T (depth (k+1)) := by
  have H (i : ℕ) (lo : depth k ≤ i) (hi : i ≤ depth (k+1)) : Agree w v T i := by
    induction i, lo using Nat.le_induction with
    | base => exact hprev
    | succ i hs ih =>
      intro t ht
      have ha : t / block k < T / block k := by
        rw [Nat.div_lt_iff_lt_mul (block_pos k), Nat.div_mul_cancel div]
        exact ht
      obtain ⟨h₁,h₂⟩ := he _ ha
      have hh := refine_block margin inv hw hv cov hl hk hk' hs hi (ih (by omega))
        (block_bounds ha) h₁ h₂ _ (Nat.mod_lt t (block_pos k))
      simpa only [Trace.shift, Nat.mul_comm (t/block k), Nat.div_add_mod] using hh
  exact H _ (depth_mono (Nat.le_succ _)) le_rfl

/-- Only the number of labels is constrained. The map need only be
correct on states that can occur. -/
def Coding {α β : Type} (S : Set α) (view : α → β) (n : ℕ) :=
  ∃ g : α → Fin (2^n), ∀ x ∈ S, ∀ y ∈ S, g x = g y → view x = view y

theorem coding_of_cover {α β : Type} {S : Set α} {view : α → β} {n : ℕ}
    (s : Finset β) (hc : s.card ≤ 2^n) (hm : ∀ x ∈ S, view x ∈ s) :
    Coding S view n := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card (Fin (2^n)) by simpa using hc)
  let g := fun x => if h : x ∈ S then e ⟨view x,hm x h⟩ else ⟨0,by positivity⟩
  refine ⟨g, fun x hx y hy he => ?_⟩
  simp only [g, dite_eq_left hx, dite_eq_left hy] at he
  exact congrArg Subtype.val (e.injective he)

theorem initial_code (cov : Covers E (depth l + size l) (W l)) (hw : light W l) :
    Coding E (cell (depth l)) (size l) := by
  apply coding_of_cover ((W l).image (cell (depth l))) (card_image_le.trans hw)
  intro x hx
  obtain ⟨y,hy,he⟩ := cov x hx
  exact mem_image.mpr ⟨y,hy,(cell_mono he (Nat.le_add_right _ _)).symm⟩

def Encodes (P : Set Point) (E : Set ℝ) (c : ℝ) (W : Dictionaries)
    (l K T m n : ℕ) : Prop :=
  ∃ g : Trace → Fin (2^n), ∀ w v, Path P E c W l K T w → Path P E c W l K T v →
    g w = g v → Agree w v T m

theorem start_code (h : Coding E (cell (depth l)) (size l)) :
    Encodes P E c W l K T (depth l) (size l*T) := by
  obtain ⟨g,hg⟩ := h
  let e : (Fin T → Fin (2^size l)) ≃ Fin (2^(size l*T)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, pow_mul])
  refine ⟨fun w => e (fun t => g (w.inc t)), fun w v hw hv he t ht => ?_⟩
  exact hg _ (hw.incs _ ht) _ (hv.incs _ ht) (congrFun (e.injective he) ⟨t,ht⟩)

theorem add_code {n : ℕ} (margin : Margin E d) (inv : Invariant E)
    (cov : Covers E (depth k + size k) (W k)) (hl : Large d k) (hk : l ≤ k) (hk' : k < K)
    (div : block k ∣ T) (hstate : Coding P (label (precision k)) (size k))
    (hc : Encodes P E c W l K T (depth k) n) :
    Encodes P E c W l K T (depth (k+1)) (n + (size k + size k) * (T/block k)) := by
  obtain ⟨g,hg⟩ := hc
  obtain ⟨s,hs⟩ := hstate
  let ends := fun (w : Trace) (a : Fin (T/block k)) =>
    (s (w.state (a.val*block k)),s (w.state (a.val*block k+block k)))
  let e : Fin (2^n) × (Fin (T/block k) → Fin (2^size k) × Fin (2^size k)) ≃
      Fin (2^(n + (size k + size k) * (T/block k))) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod]
      simp only [Fintype.card_fin, pow_add, pow_mul])
  refine ⟨fun w => e (g w, ends w), fun w v hw hv he => ?_⟩
  obtain ⟨a,b⟩ := Prod.mk.inj (e.injective he)
  apply refine_scale margin inv hw hv cov hl hk hk' div (hg _ _ hw hv a)
  intro j hj
  have h := block_bounds hj
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (congrFun b ⟨j,hj⟩)
  exact ⟨hs _ (hw.states (j*block k) (by omega)) _ (hv.states _ (by omega)) h₁,
    hs _ (hw.states _ h) _ (hv.states _ h) h₂⟩


private theorem accounting {n C : ℕ} (h : n * size k + 4*T ≤ C * size k) :
    (n + (size k + size k)*(T/block k))*size (k+1) + 4*T ≤ C * size (k+1) := by
  have hh : T/block k * (size k)^2 ≤ T := Nat.div_mul_le_self T (block k)
  rw [size_succ]
  calc
    _ = 2*(n*size k)+4*(T/block k * (size k)^2)+4*T := by ring
    _ ≤ 2*(C*size k) := by omega
    _ = _ := by ring

/-- After charging the endpoints on every scale, the cost per time
is bounded by a constant depending only on the first scale l. -/
theorem compress (margin : Margin E d) (inv : Invariant E)
    (hl : Large d l) (hlK : l ≤ K)
    (base : Coding E (cell (depth l)) (size l))
    (cov : ∀ k, l ≤ k → k < K → Covers E (depth k + size k) (W k))
    (states : ∀ k, l ≤ k → k < K → Coding P (label (precision k)) (size k)) :
    ∃ n ≤ (size l + 4)*block K, Encodes P E c W l K (block K) (depth K) n := by
  let T := block K
  let C := (size l+4)*T
  have H (k : ℕ) (hlo : l ≤ k) (hhi : k ≤ K) :
      ∃ n, n * size k + 4*T ≤ C * size k ∧ Encodes P E c W l K T (depth k) n := by
    induction k, hlo using Nat.le_induction with
    | base =>
      refine ⟨_, ?_, start_code base⟩
      unfold C
      have hh := Nat.le_mul_of_pos_right T (size_pos l)
      nlinarith
    | succ k hk ih =>
      obtain ⟨n,hn,hc⟩ := ih (by omega)
      have hd : block k ∣ T := by
        exact pow_dvd_pow_of_dvd (Nat.pow_dvd_pow 2 (show k ≤ K by omega)) 2
      exact ⟨_, accounting hn, add_code margin inv (cov k hk hhi) (hl.mono hk)
        hk hhi hd (states k hk hhi) hc⟩
  obtain ⟨n,hn,hc⟩ := H K hlK le_rfl
  exact ⟨n,Nat.le_of_mul_le_mul_right (by change n * size K ≤ C * size K; omega)
    (size_pos K),hc⟩

/-- The finite contradiction at one fixed horizon. -/
theorem finite_contradiction (margin : Margin E d) (inv : Invariant E)
    (start : P.Nonempty) (av : Available P E c)
    (hl : Large d l) (hlK : l < K)
    (hw : ∀ k, l ≤ k → k < K → light W k)
    (cov : ∀ k, l ≤ k → k < K → Covers E (depth k + size k) (W k))
    (states : ∀ k, l ≤ k → k < K → Coding P (label (precision k)) (size k))
    (sep : Separated E (2 * 2^(size l + 5)) (depth K)) :
    False := by
  obtain ⟨n,hn,hc⟩ := compress (c:=c) margin inv hl hlK.le
    (initial_code (cov l le_rfl hlK) (hw l le_rfl hlK)) cov states
  obtain ⟨g,hg⟩ := hc
  obtain ⟨f,hf,inj⟩ := branching start inv av hl hw (by positivity) sep (block K)
  have hc := Fintype.card_le_of_injective (fun a => g (f a))
    (fun a b he => inj _ _ (hg _ _ (hf a) (hf b) he))
  rw [Fintype.card_fin,Fintype.card_fin, ← pow_mul] at hc
  have hpos := block_pos K
  have hlt : n < (size l + 5)*block K := by
    simp only [add_mul] at hn ⊢
    omega
  exact (Nat.not_lt_of_ge hc) (Nat.pow_lt_pow_right (by decide) hlt)

end
end Knuth

