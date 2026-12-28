import Math.Shared.NaturalExpressions.Alphabet
namespace ThreeFours.Quotient.Letters.Choice
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
def L (p q x k : ℕ) := x=4 ∧ k=p ∨ x=7 ∧ k=q
abbrev Table := Array ℕ
def P (a : Table) (x : ℕ) := if x < 92 then a.getD x 0 else 0
def check (a : Table) (p q : ℕ) : Bool :=
  decide (P a 4 ≤ p ∧ P a 7 ≤ q ∧ P a 24 ≤ P a 4 ∧
          P a 9 ≤ P a 4 ∧ P a 44 ≤ P a 5) &&
  (List.range 92).all (fun x => (List.range 92).all (fun y =>
    decide (P a (x+y) ≤ P a x + P a y ∧ P a (x*y) ≤ P a x + P a y)))

def light4 : Table := #[6, 6, 6, 6, 1, 6, 6, 4, 2, 1, 6, 5, 3, 2, 6, 6, 2, 3, 2, 6, 3, 4, 3, 6, 1, 3, 4, 3, 2, 4, 5, 4, 3, 2, 4, 5, 2, 3, 5, 6, 3, 4, 3, 5, 4, 3, 4, 6, 2, 4, 5, 4, 3, 5, 4, 5, 4, 3, 5, 6, 3, 4, 6, 5, 3, 5, 4, 6, 4, 4, 5, 6, 3, 4, 6, 5, 4, 5, 5, 6, 4, 2, 5, 6, 4, 3, 6, 6, 4, 4, 3, 6]
theorem ok_light4 : check light4 1 4 = true := by decide +kernel
theorem end_light4 : P light4 91 = 6 := by decide +kernel
def light7 : Table := #[8, 8, 8, 8, 4, 8, 8, 1, 8, 4, 8, 5, 8, 8, 2, 8, 5, 8, 6, 8, 8, 3, 8, 6, 4, 7, 8, 8, 4, 8, 7, 5, 8, 8, 8, 5, 8, 8, 6, 8, 8, 8, 6, 8, 8, 7, 8, 8, 8, 2, 8, 8, 8, 6, 8, 8, 3, 8, 6, 8, 7, 8, 8, 4, 8, 7, 8, 8, 8, 8, 5, 8, 8, 6, 8, 8, 8, 6, 8, 8, 7, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8]
theorem ok_light7 : check light7 4 1 = true := by decide +kernel
theorem end_light7 : P light7 91 = 8 := by decide +kernel

variable {p q k x y : ℕ} {a : Table}
theorem at_two (h : check a p q = true) (x y : ℕ) :
    P a (x+y) ≤ P a x + P a y ∧ P a (x*y) ≤ P a x + P a y := by
  by_cases hx : x < 92
  · by_cases hy : y < 92
    · have h1 := (Bool.and_eq_true_iff.mp h).2
      have h2 := List.all_eq_true.mp h1 x (List.mem_range.mpr hx)
      have h3 := List.all_eq_true.mp h2 y (List.mem_range.mpr hy)
      exact of_decide_eq_true h3
    by_cases hz : x=0
    · subst x; simp
    have d := Nat.mul_le_mul_right y (show 1 ≤ x by omega)
    simp [P,show ¬x+y < 92 by omega,show ¬x*y < 92 by omega]
  by_cases hz : y=0
  · subst y; simp
  have d := Nat.mul_le_mul_left x (show 1 ≤ y by omega)
  simp [P,show ¬x+y < 92 by omega,show ¬x*y < 92 by omega]

theorem lower (h : check a p q = true) (e : Tree (L p q) k) :
    4 ≤ run id e ∧ P a (run id e) ≤ k := by
  have b : P a 4 ≤ p ∧ P a 7 ≤ q ∧ P a 24 ≤ P a 4 ∧ P a 9 ≤ P a 4 ∧ P a 44 ≤ P a 5 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have tail (x : ℕ) (g : 92 ≤ x) : P a x = 0 := by simp [P,not_lt.mpr g]
  induction e with
  | atom x i u =>
    change 4 ≤ x ∧ P a x ≤ i
    unfold L at u
    rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  | fact t ih =>
    change 4 ≤ (run id t).factorial ∧ P a (run id t).factorial ≤ _
    by_cases he : run id t = 4
    · rw [he] at ih ⊢
      exact ⟨by decide,b.2.2.1.trans ih.2⟩
    have z := (show 92 ≤ (5:ℕ).factorial by decide).trans
      (Nat.factorial_le (show 5 ≤ run id t by omega))
    rw [tail _ z]; omega
  | der t ih =>
    change 4 ≤ numDerangements (run id t) ∧ P a (numDerangements (run id t)) ≤ _
    by_cases he : run id t = 4
    · rw [he] at ih ⊢
      exact ⟨by decide,b.2.2.2.1.trans ih.2⟩
    by_cases he' : run id t = 5
    · rw [he'] at ih ⊢
      exact ⟨by decide,b.2.2.2.2.trans ih.2⟩
    have z := (show 92 ≤ 5 * numDerangements 5 by decide).trans
      (large_D (by decide) (show 5 < run id t by omega))
    rw [tail _ z]; omega
  | add s t ih jh =>
    simp only [run,id_eq]
    have := (at_two h (run id s) (run id t)).1
    omega
  | mul s t ih jh =>
    simp only [run,id_eq]
    have := (at_two h (run id s) (run id t)).2
    have z := Nat.mul_le_mul ih.1 jh.1
    omega
  | pow s t ih jh =>
    simp only [run,id_eq]
    have z : 92 ≤ run id s ^ run id t :=
      (show 92 ≤ 4^4 by decide).trans ((Nat.pow_le_pow_left ih.1 4).trans
        (Nat.pow_le_pow_right (by omega) jh.1))
    rw [tail _ z]; omega

/-- Two projections evaluated on exactly the same tree. -/
theorem reprice (e : Tree (L p q) k) :
    ∃ i j : ℕ, k=i*p+j*q ∧
      (i+4*j) ∈ costs (L 1 4) id (run id e) ∧
      (4*i+j) ∈ costs (L 4 1) id (run id e) := by
  induction e with
  | atom x k h =>
    unfold L at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨1,0,by simp,⟨.atom 4 _ (.inl ⟨rfl,rfl⟩),rfl⟩,⟨.atom 4 _ (.inl ⟨rfl,rfl⟩),rfl⟩⟩
    exact ⟨0,1,by simp,⟨.atom 7 _ (.inr ⟨rfl,rfl⟩),rfl⟩,⟨.atom 7 _ (.inr ⟨rfl,rfl⟩),rfl⟩⟩
  | fact _ ih =>
    obtain ⟨i,j,h,⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    exact ⟨i,j,h,⟨.fact u,by simp only [run,hu]⟩,⟨.fact v,by simp only [run,hv]⟩⟩
  | der _ ih =>
    obtain ⟨i,j,h,⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    exact ⟨i,j,h,⟨.der u,by simp only [run,hu]⟩,⟨.der v,by simp only [run,hv]⟩⟩
  | add _ _ ih jh =>
    obtain ⟨i,j,h,⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    obtain ⟨l,m,g,⟨s,hs⟩,⟨t,ht⟩⟩ := jh
    refine ⟨i+l,j+m,by rw [h,g]; ring,?_,?_⟩
    · rw [show i+l+4*(j+m) = (i+4*j)+(l+4*m) by omega]
      exact ⟨.add u s,by simp only [run,hu,hs]⟩
    · rw [show 4*(i+l)+(j+m) = (4*i+j)+(4*l+m) by omega]
      exact ⟨.add v t,by simp only [run,hv,ht]⟩
  | mul _ _ ih jh =>
    obtain ⟨i,j,h,⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    obtain ⟨l,m,g,⟨s,hs⟩,⟨t,ht⟩⟩ := jh
    refine ⟨i+l,j+m,by rw [h,g]; ring,?_,?_⟩
    · rw [show i+l+4*(j+m) = (i+4*j)+(l+4*m) by omega]
      exact ⟨.mul u s,by simp only [run,hu,hs]⟩
    · rw [show 4*(i+l)+(j+m) = (4*i+j)+(4*l+m) by omega]
      exact ⟨.mul v t,by simp only [run,hv,ht]⟩
  | pow _ _ ih jh =>
    obtain ⟨i,j,h,⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    obtain ⟨l,m,g,⟨s,hs⟩,⟨t,ht⟩⟩ := jh
    refine ⟨i+l,j+m,by rw [h,g]; ring,?_,?_⟩
    · rw [show i+l+4*(j+m) = (i+4*j)+(l+4*m) by omega]
      exact ⟨.pow u s,by simp only [run,hu,hs]⟩
    · rw [show 4*(i+l)+(j+m) = (4*i+j)+(4*l+m) by omega]
      exact ⟨.pow v t,by simp only [run,hv,ht]⟩

def best (p q : ℕ) := min (min (6*p) (2*p+q)) (min (p+4*q) (8*q))

theorem bounds (e : Tree (L p q) k) (he : run id e = 91) :
    ∃ i j : ℕ, k=i*p+j*q ∧ i+4*j ≥ 6 ∧ 4*i+j ≥ 8 := by
  obtain ⟨i,j,h,⟨u,hu⟩,⟨v,hv⟩⟩ := reprice e
  have f := (lower ok_light4 u).2
  have g := (lower ok_light7 v).2
  rw [hu,he,end_light4] at f
  rw [hv,he,end_light7] at g
  exact ⟨i,j,h,f,g⟩

theorem cheaper (e : Tree (L p q) k) (he : run id e = 91) : best p q ≤ k := by
  obtain ⟨i,j,rfl,h,g⟩ := bounds e he
  unfold best
  have cases : (6 ≤ i ∧ 0 ≤ j) ∨ (2 ≤ i ∧ 1 ≤ j) ∨
      (1 ≤ i ∧ 4 ≤ j) ∨ (0 ≤ i ∧ 8 ≤ j) := by omega
  rcases cases with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;>
    have h1 := Nat.mul_le_mul_right p u <;>
    have h2 := Nat.mul_le_mul_right q v <;> omega

theorem min_mem {s : Set ℕ} {u v : ℕ} (a : u ∈ s) (b : v ∈ s) : min u v ∈ s := by
  rcases le_total u v with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

theorem realize (p q : ℕ) : best p q ∈ costs (L p q) id 91 := by
  let x : Tree (L p q) p := .atom 4 _ (.inl ⟨rfl,rfl⟩)
  let y : Tree (L p q) q := .atom 7 _ (.inr ⟨rfl,rfl⟩)
  let d := Tree.der x
  let w := Tree.add y y
  let z := Tree.add w y
  apply min_mem <;> apply min_mem
  · rw [show 6*p = (p+p+p)+(p+p+p) by omega]
    exact ⟨.add (.mul (.mul x x) x) (.add (.add d d) d),rfl⟩
  · rw [show 2*p = p+p by omega]
    exact ⟨.mul (.add x d) y,rfl⟩
  · rw [show p+4*q = (p+q+q)+(q+q) by omega]
    exact ⟨.add (.mul (.add x y) y) w,rfl⟩
  · rw [show 8*q = q+q+((q+q+q)+(q+q+q)) by omega]
    exact ⟨.add (.mul y y) (.add z z),rfl⟩

theorem price91 (p q : ℕ) : IsLeast (costs (L p q) id 91) (best p q) := by
  refine ⟨realize p q,?_⟩
  rintro k ⟨e,he⟩
  exact cheaper e he

end ThreeFours.Quotient.Letters.Choice
