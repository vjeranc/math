import Math.ThreeFours.Radicals
/-! Proof-carrying straight-line expressions. The computational fields are
    natural numbers. The proof fields are forgotten by kernel arithmetic. -/
namespace ThreeFours.Tape
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem pad {i k : ℕ} {x : ℝ} (p : Writes i x) (h : i ≤ k) : Writes k x := by
  induction k,h using Nat.le_induction with
  | base => exact p
  | succ k h ih => simpa only [mul_one] using ih.mul one_digit_one

structure V where
  k : ℕ
  a : ℕ
  b : ℕ
  pos : 0 < b
  good : Writes k ((a : ℝ) / b)

def f : V := ⟨1,4,1,by decide,by simpa using four⟩
def dot : V := ⟨1,2,5,by decide,.lit (by norm_num [Literal])⟩
def rep : V := ⟨1,4,9,by decide,.lit (by norm_num [Literal])⟩
def pair : V := ⟨2,44,1,by decide,.lit (by norm_num [Literal])⟩
def double : V := ⟨2,11,25,by decide,.lit (by norm_num [Literal])⟩
def mixedF : V := ⟨2,22,5,by decide,.lit (by norm_num [Literal])⟩
def mixed : V := ⟨2,40,9,by decide,.lit (by norm_num [Literal])⟩
def triple : V := ⟨3,444,1,by decide,.lit (by norm_num [Literal])⟩
def t1 : V := ⟨3,222,5,by decide,.lit (by norm_num [Literal])⟩
def t2 : V := ⟨3,111,25,by decide,.lit (by norm_num [Literal])⟩
def t3 : V := ⟨3,111,250,by decide,.lit (by norm_num [Literal])⟩
def t4 : V := ⟨3,400,9,by decide,.lit (by norm_num [Literal])⟩

theorem V.nz (x : V) : (x.b:ℝ) ≠ 0 := by exact_mod_cast x.pos.ne'
theorem V.nat (x : V) {n : ℕ} (e : x.a = n*x.b) : Writes x.k (n:ℝ) := by
  have t := x.good
  rwa [e,Nat.cast_mul,mul_div_cancel_right₀ _ x.nz] at t

def add (x y : V) : V :=
  ⟨x.k+y.k,x.a*y.b+y.a*x.b,x.b*y.b,Nat.mul_pos x.pos y.pos,by
    push_cast
    rw [mul_comm (y.a:ℝ) (x.b:ℝ),← div_add_div _ _ x.nz y.nz]
    exact x.good.add y.good⟩

def minus (x y : V) : V :=
  if e : y.a*x.b ≤ x.a*y.b then
    ⟨x.k+y.k,x.a*y.b-y.a*x.b,x.b*y.b,Nat.mul_pos x.pos y.pos,by
      rw [Nat.cast_sub e]
      push_cast
      rw [mul_comm (y.a:ℝ) (x.b:ℝ),← div_sub_div _ _ x.nz y.nz]
      exact x.good.sub y.good⟩
  else
    ⟨x.k+y.k,y.a*x.b-x.a*y.b,x.b*y.b,Nat.mul_pos x.pos y.pos,by
      rw [Nat.cast_sub (le_of_not_ge e)]
      push_cast
      rw [mul_comm (x.a:ℝ) (y.b:ℝ),mul_comm (x.b:ℝ) (y.b:ℝ),← div_sub_div _ _ y.nz x.nz, Nat.add_comm x.k y.k]
      exact y.good.sub x.good⟩

def mul (x y : V) : V :=
  ⟨x.k+y.k,x.a*y.a,x.b*y.b,Nat.mul_pos x.pos y.pos,by
    push_cast
    rw [← div_mul_div_comm]
    exact x.good.mul y.good⟩

def div (x y : V) : V :=
  if e : 0 < y.a then
    ⟨x.k+y.k,x.a*y.b,x.b*y.a,Nat.mul_pos x.pos e,by
      have t := x.good.div y.good (div_ne_zero (by exact_mod_cast e.ne') y.nz)
      push_cast
      rw [← div_mul_div_comm]
      rw [div_eq_mul_inv,inv_div] at t
      exact t⟩
  else f

def fact (n : ℕ) (x : V) : V :=
  if h : x.a=n*x.b then
    ⟨x.k,n.factorial,1,by decide,by simpa using (x.nat h).fact⟩
  else f

def der (n : ℕ) (x : V) : V :=
  if h : x.a=n*x.b then
    ⟨x.k,numDerangements n,1,by decide,by simpa using (x.nat h).der⟩
  else f

def root (a b : ℕ) (x : V) : V :=
  if h : 0 < b ∧ x.a*b^2=a^2*x.b then
    ⟨x.k,a,b,h.1,by
      have nz : (b:ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
      have e : (x.a:ℝ)/x.b = ((a:ℝ)/b)^2 := by
        rw [div_pow,div_eq_div_iff x.nz (pow_ne_zero _ nz)]
        exact_mod_cast h.2
      have w := x.good
      rw [e] at w
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ (a:ℝ)/b)] using w.sqrt (sq_nonneg _)⟩
  else f

def power (m : ℕ) (x y : V) : V :=
  if h : y.a=m*y.b ∧ 0 < x.a then
    ⟨x.k+y.k,x.a^m,x.b^m,pow_pos x.pos _,by
      have h' : (0:ℝ) < (x.a:ℝ)/x.b := div_pos (by exact_mod_cast h.2) (by exact_mod_cast x.pos)
      have t := x.good.pow (y.nat h.1) (.inl h')
      rw [abs_of_pos h',Real.rpow_natCast,div_pow] at t
      simpa only [Nat.cast_pow] using t⟩
  else f

/-- Rational powers can be checked by supplying a candidate result. -/
def rationalPower (a b : ℕ) (x y : V) : V :=
  if h : 0 < b ∧ 0 < x.a ∧ a^y.b*x.b^y.a = x.a^y.a*b^y.b then
    ⟨x.k+y.k,a,b,h.1,by
      have t : (0:ℝ) < (x.a:ℝ)/x.b := div_pos (by exact_mod_cast h.2.1) (by exact_mod_cast x.pos)
      have g : ((a:ℝ)/b) = ((x.a:ℝ)/x.b)^((y.a:ℝ)/y.b) := by
        apply pow_left_inj₀ (by positivity) (Real.rpow_nonneg t.le _) y.pos.ne' |>.mp
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul t.le, div_mul_cancel₀ _ y.nz,Real.rpow_natCast]
        rw [div_pow,div_pow]
        rw [div_eq_div_iff (pow_ne_zero _ (by exact_mod_cast h.1.ne')) (pow_ne_zero _ x.nz)]
        exact_mod_cast h.2.2
      rw [g, ← abs_of_pos t]
      exact x.good.pow y.good (.inl t)⟩
  else f

def Upper (j : ℕ) (ns : List ℕ) := ∀ n ∈ ns, Writes j (n:ℝ)
theorem Upper.join {j : ℕ} {a b : List ℕ} (x : Upper j a) (y : Upper j b) : Upper j (a++b) :=
  fun n h => (List.mem_append.mp h).elim (x n) (y n)

def valid (k : ℕ) : List ℕ → List V → Bool
  | [], [] => true
  | n::ns, p::ps => (p.k ≤ k && p.a == n*p.b) && valid k ns ps
  | _, _ => false

theorem checked (k : ℕ) (ns : List ℕ) (ps : List V) (ok : valid k ns ps = true) :
    Upper k ns := by
  induction ns generalizing ps with
  | nil => simp [Upper]
  | cons n ns ih =>
    cases ps with
    | nil => simp [valid] at ok
    | cons p ps =>
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      intro t ht
      rcases List.mem_cons.mp ht with rfl|v
      · exact pad (p.nat ok.1.2) ok.1.1
      exact ih ps ok.2 t v

#print axioms checked
end ThreeFours.Tape
