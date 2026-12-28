import Math.Shared.NaturalExpressions.Grammar
/-! All exact reusable summaries of natural addition. The tail has one
    congruence class for each residue. The prefix retains exact values. -/
namespace ThreeFours.Quotient
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {A : Type*} {q : ℕ → A} {m t x y z : ℕ}

def Tail (t m x y : ℕ) := x=y ∨ (t ≤ x ∧ t ≤ y ∧ x ≡ y [MOD m])
def Holds (t m : ℕ) (f : ℕ → ℕ) := ∀ a b, Tail t m a b → Tail t m (f a) (f b)
def Forward (q : ℕ → A) := ∀ a b d : ℕ, q a = q b → q (a+d) = q (b+d)

theorem Tail.symm (e : Tail t m x y) : Tail t m y x := by
  rcases e with e|⟨a,b,c⟩
  · exact .inl e.symm
  exact .inr ⟨b,a,c.symm⟩

theorem Tail.trans (e : Tail t m x y) (f : Tail t m y z) : Tail t m x z := by
  rcases e with rfl|⟨a,b,c⟩
  · exact f
  rcases f with rfl|⟨d,g,h⟩
  · exact .inr ⟨a,b,c⟩
  exact .inr ⟨a,g,c.trans h⟩

theorem Tail.cong (e : Tail t m x y) : x ≡ y [MOD m] := by
  rcases e with rfl|h
  · exact .refl _
  exact h.2.2

theorem Tail.add (e : Tail t m x y) (d : ℕ) : Tail t m (x+d) (y+d) := by
  rcases e with rfl|⟨a,b,c⟩
  · exact .inl rfl
  exact .inr ⟨by omega,by omega,c.add_right d⟩

theorem Tail.mul (e : Tail t m x y) (d : ℕ) : Tail t m (x*d) (y*d) := by
  rcases e with rfl|⟨a,b,c⟩
  · exact .inl rfl
  by_cases h : d = 0
  · exact .inl (by simp [h])
  have pd : 1 ≤ d := by omega
  exact .inr ⟨by nlinarith,by nlinarith,c.mul_right d⟩

theorem Forward.classify (h : Forward q) (ne : ¬Function.Injective q) :
    ∃ t m : ℕ, 0 < m ∧ ∀ x y, q x = q y ↔ Tail t m x y := by
  classical
  have coll : ∃ t : ℕ, ∃ d : ℕ, 0 < d ∧ q t = q (t+d) := by
    unfold Function.Injective at ne
    push Not at ne
    obtain ⟨a,b,e,f⟩ := ne
    rcases lt_or_gt_of_ne f with l|l
    · exact ⟨a,b-a,by omega,by simpa [Nat.add_sub_of_le l.le]⟩
    exact ⟨b,a-b,by omega,by simpa [Nat.add_sub_of_le l.le] using e.symm⟩
  let t := Nat.find coll
  obtain ⟨d,hd,per⟩ := Nat.find_spec coll
  let s (n : ℕ) := q (t+n)
  have f : Forward s := by
    intro a b r e
    simpa [s,Nat.add_assoc] using h (t+a) (t+b) r e
  have zero : s 0 = s d := per
  have repeat' (a k : ℕ) : s a = s (a+d*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply ih.trans
      simpa only [zero_add,Nat.mul_succ,← Nat.add_assoc,add_comm d (a+d*k)]
        using f 0 d (a+d*k) zero
  have cancel (a b k : ℕ) (e : s (a+k) = s (b+k)) : s a = s b := by
    have le : k ≤ d*k := by nlinarith
    have g := f _ _ (d*k-k) e
    rw [Nat.add_assoc,Nat.add_assoc,Nat.add_sub_of_le le] at g
    exact (repeat' a k).trans (g.trans (repeat' b k).symm)
  have ar : Arithmetic s := by
    have add {a b c d : ℕ} (u : s a = s b) (v : s c = s d) : s (a+c) = s (b+d) :=
      (f a b c u).trans (by simpa only [add_comm _ b] using f c d b v)
    refine ⟨add,?_⟩
    intro a b c e ca eb ab ce
    apply cancel _ _ c
    rw [Nat.sub_add_cancel ca]
    have ceq := add (rfl : s (b-e) = _) ce.symm
    rw [Nat.sub_add_cancel eb] at ceq
    exact ab.trans ceq
  obtain ⟨m,pm,md⟩ := ar.classify (by intro inj; have := inj zero; omega)
  refine ⟨t,m,pm,fun a b => ?_⟩
  have onTail (ha : t ≤ a) (hb : t ≤ b) : q a = q b ↔ a ≡ b [MOD m] := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
    exact ⟨fun e => ((md i j).mp e).add_left t,
      fun e => (md i j).mpr (Nat.ModEq.add_left_cancel' _ e)⟩
  have low {i j : ℕ} (lt : i < j) (e : q i = q j) : t ≤ i :=
    Nat.find_min' coll ⟨j-i,by omega,by simpa [Nat.add_sub_of_le lt.le]⟩
  constructor
  · intro e
    rcases lt_trichotomy a b with l|l|l
    · have ha := low l e
      exact .inr ⟨ha,by omega,(onTail ha (by omega)).mp e⟩
    · exact .inl l
    have hb := low l e.symm
    exact .inr ⟨by omega,hb,(onTail (by omega) hb).mp e⟩
  rintro (rfl|⟨ha,hb,g⟩)
  · rfl
  exact (onTail ha hb).mpr g

theorem Tail.step (l : t ≤ x) : Tail t m x (x+m) :=
  .inr ⟨l,by omega,by simp [Nat.ModEq]⟩

/-- Only one period step has to be tested, even for an arbitrary operation. -/
theorem one_step (f : ℕ → ℕ) :
    Holds t m f ↔ ∀ x, t ≤ x → Tail t m (f x) (f (x+m)) := by
  refine ⟨fun h a l => h _ _ (Tail.step l),?_⟩
  intro h a b ab
  rcases ab with rfl|⟨ha,hb,e⟩
  · exact .inl rfl
  have g {x y : ℕ} (le : x ≤ y) (big : t ≤ x) (e : x ≡ y [MOD m]) :
      Tail t m (f x) (f y) := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp e
    rw [show y=x+m*k by omega]
    clear hk
    induction k with
    | zero => exact .inl (by simp)
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ih.trans (h _ (by omega))
  rcases le_total a b with l|l
  · exact g l ha e
  exact (g l hb e.symm).symm

theorem fact_iff (hm : 0 < m) : Holds t m Nat.factorial ↔ m ∣ t.factorial := by
  constructor
  · intro f
    have u := (f _ _ (Tail.step (le_refl t))).cong
    exact (u.dvd_iff (dvd_refl m)).mpr (Nat.dvd_factorial hm (by omega))
  intro e a b h
  rcases h with rfl|⟨x,y,_⟩
  · exact .inl rfl
  have v (n : ℕ) (p : t ≤ n) := (e.trans (Nat.factorial_dvd_factorial p)).modEq_zero_nat
  exact .inr ⟨x.trans (Nat.self_le_factorial a),y.trans (Nat.self_le_factorial b),
    (v a x).trans (v b y).symm⟩

end ThreeFours.Quotient
