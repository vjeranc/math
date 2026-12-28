import Math.ThreeFours.ResidueCharts

/-! No single prime in the small residue charts can reject a target by
looking only at its output residue. Even two signed integer atoms suffice. -/
namespace ThreeFours.OnePrime
open QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

theorem seed {x : ℕ} (h : x ∈ seeds) : Writes 1 x := by
  have one : Writes 1 (1:ℕ) := by simpa using one_digit_one
  have four' : Writes 1 (4:ℕ) := by norm_num; exact four
  have two : Writes 1 (2:ℕ) := by
    have r := four.sqrt (by norm_num)
    norm_num at r ⊢
    exact r
  have nine := four'.der
  rw [show numDerangements 4 = 9 by decide] at nine
  have three : Writes 1 (3:ℕ) := by
    have r := nine.sqrt (by positivity)
    norm_num at r ⊢
    exact r
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa using one.der
  · exact one
  · exact two
  · exact three
  · exact four'
  · exact three.fact
  · exact nine
  · exact four'.fact
  · exact three.fact.fact
  · exact nine.fact
  · exact four'.fact.fact

private def step (q : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x%q
  | i+1 => derMod q (step q x i)

private theorem lift_step {p x : ℕ} (hp : 0 < p) (h : x ∈ seeds) (i : ℕ) :
    ∃ n : ℕ, Writes 1 n ∧ n % (2*p) = step (2*p) x i := by
  induction i with
  | zero => exact ⟨x,seed h,rfl⟩
  | succ i ih =>
    obtain ⟨n,w,e⟩ := ih
    exact ⟨_,w.der,by rw [der_period _ _ (by omega) (by simp),e,step]⟩

private def atoms (p : ℕ) :=
  seeds.flatMap fun x => (List.range 5).flatMap fun i =>
    let t := step (2*p) x i % p
    [t, (p-t)%p]

private theorem lift_atom {p a : ℕ} (hp : 0 < p) (h : a ∈ atoms p) :
    ∃ n : ℤ, Writes 1 n ∧ (n:ZMod p) = (a:ZMod p) := by
  obtain ⟨x,hx,f⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp f
  obtain ⟨n,w,r⟩ := lift_step hp hx i
  have t : n%p = step (2*p) x i % p := by
    rw [← r, Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl
  · exact ⟨n,by simpa using w,by rw [← t,ZMod.natCast_mod, Int.cast_natCast]⟩
  refine ⟨-(n:ℤ),by simpa using w.neg,?_⟩
  rw [← t,ZMod.natCast_mod,Nat.cast_sub (Nat.mod_lt n hp).le,ZMod.natCast_self,
    zero_sub,ZMod.natCast_mod,Int.cast_neg,Int.cast_natCast]

private def mask (l : List ℕ) := l.foldr (fun i m => m ||| (1 <<< i)) (0:ℕ)
private theorem in_mask {l : List ℕ} {a : ℕ} (h : (mask l).testBit a = true) : a ∈ l := by
  induction l with
  | nil => simp [mask] at h
  | cons i l ih =>
    change (mask l ||| 1 <<< i).testBit a = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact List.mem_cons_of_mem _ (ih h)
    · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      have e : a = i := by
        by_contra bad
        have lt : 1 < 2^(a-i) := one_lt_pow₀ (by decide) (by omega)
        exact Bool.false_ne_true ((Nat.testBit_lt_two_pow lt).symm.trans h.2)
      exact List.mem_cons.mpr (.inl e)

private def sums (p : ℕ) :=
  let a := (atoms p).eraseDups
  a.flatMap fun x => a.map fun y => (x+y)%p

private theorem checked : ∀ p : Fin 266, p.val.Prime →
    ∀ a : Fin p.val, (mask (sums p.val)).testBit a.val = true := by
  decide +kernel

/-- Each residue has an actual signed integer witness with two fours. -/
theorem onto {p : ℕ} (hp : p.Prime) (small : p ≤ 265) (r : ZMod p) :
    ∃ n : ℤ, Writes 2 n ∧ (n:ZMod p) = r := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have h : r.val ∈ sums p := in_mask (checked ⟨p,by omega⟩ hp ⟨r.val,ZMod.val_lt r⟩)
  obtain ⟨x,hx,u⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,t⟩ := List.mem_map.mp u
  obtain ⟨a,wa,ea⟩ := lift_atom hp.pos (List.mem_eraseDups.mp hx)
  obtain ⟨b,wb,eb⟩ := lift_atom hp.pos (List.mem_eraseDups.mp hy)
  refine ⟨a+b,by rw [Int.cast_add]; exact wa.add wb,?_⟩
  calc
    _ = (((x+y)%p:ℕ):ZMod p) := by rw [Int.cast_add,ea,eb,ZMod.natCast_mod,Nat.cast_add]
    _ = r := by rw [t,ZMod.natCast_zmod_val r]

theorem onto_three {p : ℕ} (hp : p.Prime) (small : p ≤ 265) (r : ZMod p) :
    ∃ n : ℤ, Writes 3 n ∧ (n:ZMod p) = r := by
  obtain ⟨n,w,h⟩ := onto hp small r
  have z : Writes 1 0 := by simpa using (seed (x:=0) (by simp [seeds]))
  exact ⟨n,by simpa using w.add z,h⟩

private theorem large (m : ℕ) : ∃ n : ℕ, Writes 1 n ∧ m + 4 ≤ n := by
  induction m with
  | zero => exact ⟨4,by norm_num; exact four,by decide⟩
  | succ m ih =>
    obtain ⟨n,w,h⟩ := ih
    obtain ⟨a,rfl⟩ : ∃ a : ℕ, n = a+1 := ⟨n-1,by omega⟩
    have lo : 2 ≤ a.factorial := Nat.factorial_le (show 2 ≤ a by omega)
    exact ⟨_,w.fact,by rw [Nat.factorial_succ]; nlinarith⟩

/-- Above any cutoff, every residue contains a positive integer written
with three fours. The extra digit supplies an arbitrarily large multiple. -/
theorem unbounded {p : ℕ} (hp : p.Prime) (small : p ≤ 265) (r : ZMod p) (L : ℕ) :
    ∃ n : ℕ, L < n ∧ Writes 3 n ∧ (n:ZMod p) = r := by
  obtain ⟨x,wx,hx⟩ := onto hp small r
  obtain ⟨a,wa,ha⟩ := large (p + L + x.natAbs)
  have f := Nat.self_le_factorial a
  have zero := (ZMod.natCast_eq_zero_iff a.factorial p).mpr
    (Nat.dvd_factorial hp.pos (by omega))
  let n := (x + (a.factorial:ℤ)).toNat
  have eq : (n:ℤ) = x + a.factorial := Int.toNat_of_nonneg (by omega)
  refine ⟨n,by omega,?_,?_⟩
  · have t := congrArg (Int.cast (R:=ℝ)) eq
    push_cast at t
    rw [t]
    exact wx.add wa.fact
  · have t := congrArg (Int.cast (R:=ZMod p)) eq
    rw [Int.cast_natCast,Int.cast_add,Int.cast_natCast,hx,zero,add_zero] at t
    exact t

#print axioms unbounded
end ThreeFours.OnePrime
