import Math.FourCountBounds.Circuit
/-! A coverage theorem for a whole range of budgets. An integer bit represents
an entire residue class. Only witnesses for the two generating lists are needed. -/
namespace ThreeFours.Tape
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open Int

variable {b n i j k d e r s t m a c : ℕ} {xs ys : List ℕ}

/-- A signed representative of a residue with a certified cost and radius. -/
def Rep (b k d i : ℕ) := ∃ z : ℤ, z.natAbs ≤ d ∧ Writes k (z:ℝ) ∧ (b:ℤ) ∣ (i:ℤ)-z

theorem Rep.add (u : Rep b k d i) (v : Rep b j e r) : Rep b (k+j) (d+e) (i+r) := by
  obtain ⟨x,p,w,h⟩ := u
  obtain ⟨y,q,z,l⟩ := v
  refine ⟨x+y,(Int.natAbs_add_le _ _).trans (Nat.add_le_add p q),
    by rw [Int.cast_add]; exact w.add z,?_⟩
  rw [Nat.cast_add,add_sub_add_comm]
  exact dvd_add h l

def Good (b k d t : ℕ) := ∀ i, t.testBit i = true → Rep b k d i

theorem Good.weaken {b k d t e} (g : Good b k d t) (h : d ≤ e) : Good b k e t := by
  intro i ht
  obtain ⟨z,l,w,f⟩ := g i ht
  exact ⟨z,l.trans h,w,f⟩

theorem Good.join (p : Good b k d s) (q : Good b k d t) : Good b k d (s ||| t) := by
  intro i h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (p i) (q i)

theorem Good.shift (p : Good b k d s) (q : Rep b j e r) : Good b (k+j) (d+e) (s <<< r) := by
  intro i h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  have v := (p _ h.2).add q
  rwa [Nat.sub_add_cancel h.1] at v

/-- Only the output bits are reduced. The witnesses retain their original sizes. -/
def tile (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (2^(x%b) ||| 2^(b-x%b)) ||| tile b xs

def spread (b s : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => ((s <<< (x%b)) ||| (s <<< (b-x%b))) ||| spread b s xs

def Bank (k d : ℕ) (xs : List ℕ) := Upper k xs ∧ ∀ x ∈ xs, x ≤ d

theorem Upper.bank (p : Upper k xs) (d : ℕ) (h : xs.all (· ≤ d) = true) : Bank k d xs := by
  exact ⟨p,by simpa only [List.all_eq_true,decide_eq_true_eq] using h⟩

theorem Bank.join (p : Bank k d xs) (q : Bank k d ys) : Bank k d (xs++ys) :=
  ⟨p.1.join q.1,fun x h => (List.mem_append.mp h).elim (p.2 x) (q.2 x)⟩
theorem Bank.pad (p : Bank k d xs) (h : k ≤ j) : Bank j d xs :=
  ⟨fun x u => Tape.pad (p.1 x u) h, p.2⟩
theorem Bank.tail {x} (p : Bank k d (x::xs)) : Bank k d xs :=
  ⟨fun y h => p.1 y (.tail _ h), fun y h => p.2 y (.tail _ h)⟩

theorem both (hb : 0 < b) (h : n ≤ d) (w : Writes k (n:ℝ)) :
    Rep b k d (n%b) ∧ Rep b k d (b-n%b) := by
  have e : (n:ℤ) = ↑(n%b) + (b:ℤ)*↑(n/b) := by exact_mod_cast (Nat.mod_add_div n b).symm
  constructor
  · refine ⟨n,by simpa,by simpa, -(↑(n/b):ℤ),?_⟩
    linear_combination -e
  refine ⟨-(n:ℤ),by simpa,by simpa using w.neg,1+↑(n/b),?_⟩
  rw [Nat.cast_sub (Nat.mod_lt n hb).le]
  linear_combination e

theorem single (p : Rep b k d i) : Good b k d (2^i) := by
  intro j u
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at u
  exact u ▸ p

theorem tile_good (hb : 0 < b) (p : Bank k d xs) : Good b k d (tile b xs) := by
  induction xs with
  | nil => simp [Good,tile]
  | cons x xs ih =>
    obtain ⟨g,f⟩ := both hb (p.2 x (.head _)) (p.1 x (.head _))
    exact ((single g).join (single f)).join (ih p.tail)

theorem spread_good (hb : 0 < b) (p : Good b k d s) (q : Bank j e ys) :
    Good b (k+j) (d+e) (spread b s ys) := by
  induction ys with
  | nil => simp [Good,spread]
  | cons x xs ih =>
    obtain ⟨g,f⟩ := both hb (q.2 x (.head _)) (q.1 x (.head _))
    exact ((p.shift g).join (p.shift f)).join (ih q.tail)

/-- A single word identity checks simultaneous coverage. -/
def full (b t : ℕ) := ((t ||| (t >>> b)) % (2^b)) == 2^b - 1
def Complete (b k d : ℕ) := ∀ i < b, Rep b k d i

theorem Good.complete (p : Good b k d t) (u : full b t = true) : Complete b k d := by
  intro i hi
  have h := congrArg (fun w : ℕ => w.testBit i) (beq_iff_eq.mp u)
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.true_and,Bool.or_eq_true] at h
  rcases h with l|l
  · exact p i l
  obtain ⟨z,f,w,v⟩ := p _ l
  refine ⟨z,f,w,?_⟩
  rw [Nat.cast_add,add_sub_assoc] at v
  exact (dvd_add_right (dvd_refl _)).mp v

def Range (k n : ℕ) := ∀ x ≤ n, Writes k (x:ℝ)

/-- The interval of integers from -n through n, using exactly k fours. -/
def SignedRange (k n : ℕ) := ∀ x : ℤ, x.natAbs ≤ n → Writes k (x:ℝ)

/-- Negation is free in the real grammar. -/
theorem Range.signed (h : Range k n) : SignedRange k n := by
  intro x hx
  have w := h _ hx
  rw [show (x.natAbs:ℝ) = |(x:ℝ)| by simp] at w
  rcases abs_choice (x:ℝ) with e|e
  · rwa [e] at w
  rw [e] at w
  simpa using w.neg

theorem Good.range (p : Good b k d t) (h : (t % 2^(n+1)) == 2^(n+1)-1)
    (sm : d+n < b) : Range k n := by
  intro x hx
  have e := congrArg (fun w : ℕ => w.testBit x) (beq_iff_eq.mp h)
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show x < n+1 by omega),Bool.true_and] at e
  obtain ⟨z,s,w,u⟩ := p _ e
  have dv := Int.natAbs_dvd_natAbs.mpr u
  have eq : (x:ℤ) - z = 0 := by
    by_contra v
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr v) dv
    have := Int.natAbs_sub_le (x:ℤ) z
    omega
  rw [← sub_eq_zero.mp eq] at w
  simpa using w

theorem Complete.lift (hb : 0 < b) (base : Writes j (b:ℝ)) (digits : Complete b k d)
    (low : Range r s) (lim : n+d ≤ b*s) : Range (r+(j+k)) n := by
  intro x hx
  obtain ⟨z,u,h,v⟩ := digits _ (Nat.mod_lt x hb)
  have f : (b:ℤ) ∣ (x:ℤ) - z := by
    obtain ⟨q,hq⟩ := v
    have t : (x:ℤ) = ↑(x%b)+(b:ℤ)*↑(x/b) := by exact_mod_cast (Nat.mod_add_div x b).symm
    exact ⟨q+↑(x/b),by linear_combination hq + t⟩
  obtain ⟨q,e⟩ := f
  have short : q.natAbs ≤ s := by
    apply le_of_mul_le_mul_left _ hb
    have t := Int.natAbs_sub_le (x:ℤ) z
    rw [e,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at t
    omega
  have a := low.signed q short
  have ex : (x:ℝ) = (q:ℝ)*b+(z:ℝ) := by
    have eq : (x:ℤ) = q*b+z := by rw [mul_comm]; exact sub_eq_iff_eq_add.mp e
    exact_mod_cast eq
  rw [ex,← Nat.add_assoc]
  exact (a.mul base).add h

theorem tower (hb : 0 < b) (base : Writes j (b:ℝ)) (digits : Complete b k d)
    (seed : Range r (c+a)) (guard : d+a ≤ b*a) (t : ℕ) :
    Range (r+(j+k)*t) (c*b^t+a) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    apply digits.lift hb base ih
    rw [pow_succ]
    nlinarith

#print axioms tower
#print axioms Good.complete
end ThreeFours.Tape
