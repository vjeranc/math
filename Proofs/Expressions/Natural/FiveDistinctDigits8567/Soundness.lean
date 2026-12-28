import Proofs.Expressions.Natural.FiveDistinctDigits8567.Certificate
namespace ThreeFours.Quotient.Letters.Variety
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {c : Cert} {m i j x y z k : ℕ}

theorem top (c : Cert) (i : ℕ) (h : T < x) : ok c i x = true := by
  simp [ok,h]

theorem yes (h : ok c i x = true) (hi : i ≤ 2) (hx : x ≤ T) : x ∈ layer c i := by
  simpa [ok,hi,not_lt.mpr hx,member] using h

theorem no (h : ¬ok c i x = true) (hi : 3 ≤ i) : x ∈ layer c i := by
  have hx : x ≤ T := le_of_not_gt (fun e => h (top c i e))
  simpa [ok,show ¬i ≤ 2 by omega,not_lt.mpr hx,member] using h

theorem up (h : unary c i = true) (hx : ok c i x = true) :
    ok c i x.factorial = true ∧ ok c i (numDerangements x) = true := by
  by_cases g : x < 8
  · have u := List.all_eq_true.mp h x (List.mem_range.mpr g)
    simpa [hx] using u
  have f := (show T < (8:ℕ).factorial by decide).trans_le (Nat.factorial_le (by omega : 8 ≤ x))
  have d : T < numDerangements x := by
    rcases (show 8 ≤ x by omega).eq_or_lt with rfl|e
    · decide
    exact (show T < 8 * numDerangements 8 by decide).trans_le (large_D (by decide) e)
  exact ⟨top c i f,top c i d⟩

theorem sums (h : binary c i j = true) (g : i ≤ j) (p : 0 < i)
    (w : i+j ≤ 5) (hx : ok c i x = true) (hy : ok c j y = true)
    (u : 1 ≤ x) (v : 1 ≤ y) :
    ok c (i+j) (x+y) = true ∧ (2 ≤ x → 2 ≤ y → ok c (i+j) (x*y) = true) := by
  have ax := Nat.mul_le_mul_left x v
  have ay := Nat.mul_le_mul_right y u
  by_cases big : T < x ∨ T < y
  · exact ⟨top c _ (by omega),fun _ _ => top c _ (by omega)⟩
  have b := List.all_eq_true.mp h x (yes hx (by omega) (by omega))
  by_cases l : i+j ≤ 3
  · simp only [l,ite_true] at b
    have d := List.all_eq_true.mp b y (yes hy (by omega) (by omega))
    exact ⟨(Bool.and_eq_true_iff.mp d).1,fun _ _ => (Bool.and_eq_true_iff.mp d).2⟩
  simp only [l,ite_false] at b
  constructor
  · by_contra f
    have d := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp b _ (no f (by omega)))).1
    simp [show ¬x+y ≤ x by omega,hy] at d
  intro lx ly
  by_contra f
  have d := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp b _ (no f (by omega)))).2
  simp [Nat.mul_div_cancel_left _ (by omega : 0 < x),show ¬x<2 by omega,
    show ¬y<2 by omega,hy] at d

theorem power (h : powers c i j = true) (hx : ok c i x = true) (hy : ok c j y = true)
    (u : 2 ≤ x) (v : 2 ≤ y) : ok c (i+j) (x^y) = true := by
  by_cases g : x^y > T
  · exact top c _ g
  have a : x < 93 := by
    by_contra! h
    have f := (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right (by omega) v)
    unfold T at g
    omega
  have b : y < 14 := by
    by_contra! h
    have f := (Nat.pow_le_pow_left u 14).trans (Nat.pow_le_pow_right (by omega) h)
    unfold T at g
    omega
  have d := List.all_eq_true.mp h x (List.mem_range.mpr a)
  simp only [show ¬x<2 by omega,ite_false] at d
  have e := List.all_eq_true.mp d y (List.mem_range.mpr b)
  simpa [show ¬y<2 by omega,g,hx,hy] using e

theorem row (h : check c m = true) (p : 0 < i) (g : i ≤ 5) :
    unary c i = true ∧ ok c i T = false ∧
    ∀ j, 0 < j → i+j ≤ 5 → ((i ≤ j → binary c i j = true) ∧ powers c i j = true) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have r := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_range.mpr (by omega))
  obtain ⟨f,w⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨u,b⟩ := Bool.and_eq_true_iff.mp f
  refine ⟨u,by simpa using b,?_⟩
  intro j hj gj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have t := List.all_eq_true.mp w j (List.mem_range.mpr (by omega))
  obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp t
  exact ⟨fun le => by simpa [le] using d,e⟩

theorem both (h : check c m = true) (p : 0 < i) (q : 0 < j) (g : i+j ≤ 5)
    (hx : ok c i x = true) (hy : ok c j y = true) (u : 1 ≤ x) (v : 1 ≤ y) :
    ok c (i+j) (x+y) = true ∧ (2 ≤ x → 2 ≤ y → ok c (i+j) (x*y) = true) := by
  rcases le_total i j with l|l
  · exact sums (((row h p (by omega)).2.2 _ q g).1 l) l p g hx hy u v
  have b := sums (((row h q (by omega)).2.2 _ p (by omega)).1 l) l q (by omega) hy hx v u
  rw [Nat.add_comm i j,Nat.add_comm x y,Nat.mul_comm x y]
  exact ⟨b.1,fun e f => b.2 f e⟩

theorem leaf (h : check c m = true) (g : minusClass m x k) : ok c k x = true := by
  obtain ⟨u,rfl,v⟩ := g
  have f := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 x (List.mem_range.mpr (by omega))
  simpa [v] using f

theorem valid (h : check c m = true) (r : Rise (minusClass m) x k) :
    0 < k ∧ (k ≤ 5 → ok c k x = true) := by
  induction r with
  | lit g => exact ⟨by have := g.2.1; omega,fun _ => leaf h g⟩
  | @low a n k g l =>
    obtain ⟨u,rfl,v⟩ := g
    unfold Low at l
    have e : key n = key a := by simp [key,show n ≤ 3 by omega,l.1]
    exact ⟨by decide,fun _ => leaf h ⟨by omega,rfl,by rwa [e]⟩⟩
  | fact _ _ ih => exact ⟨ih.1,fun g => (up (row h ih.1 g).1 (ih.2 g)).1⟩
  | der _ _ ih => exact ⟨ih.1,fun g => (up (row h ih.1 g).1 (ih.2 g)).2⟩
  | add u v _ _ ih jh =>
    exact ⟨by omega,fun g => (both h ih.1 jh.1 g (ih.2 (by omega)) (jh.2 (by omega)) u v).1⟩
  | mul u v _ _ ih jh =>
    exact ⟨by omega,fun g => (both h ih.1 jh.1 g (ih.2 (by omega)) (jh.2 (by omega))
      (by omega) (by omega)).2 u v⟩
  | pow u v _ _ ih jh =>
    exact ⟨by omega,fun g => power (((row h ih.1 (by omega)).2.2 _ jh.1 g).2)
      (ih.2 (by omega)) (jh.2 (by omega)) u v⟩

theorem exclude (h : check c m = true) (e : Tree (minusClass m) k) (v : run id e = T) :
    5 < k := by
  by_contra! hi
  obtain ⟨j,l,w⟩ := normalize e
  rw [v] at w
  have g : j ≤ 5 := l.trans hi
  have d := valid h w
  exact Bool.false_ne_true ((row h d.1 g).2.1.symm.trans (d.2 g))

end ThreeFours.Quotient.Letters.Variety
