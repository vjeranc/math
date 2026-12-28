import Math.ThreeFours.Residues

set_option autoImplicit false

/-! ## Cancellation with real intermediate values -/

/-! A uniform valuation bound for the rational power of a sum of
proportional one-digit radicals. -/
namespace ThreeFours.Cancel
local instance sumvalPrime : Fact (Nat.Prime 59) := ⟨by decide⟩

structure SumData (X Y q Q : ℚ) (h : ℕ) : Prop where
  dyadic : ∃ j : ℕ, h = 2^(j+1)
  order : Y ≤ X
  ratio : X * q^h = Y
  total : X * (1+q)^h = Q
  nz : 1+q ≠ 0

namespace SumData
variable {X Y q Q : ℚ} {h : ℕ}

theorem even (s : SumData X Y q Q h) : Even h := by
  obtain ⟨j,rfl⟩ := s.dyadic
  exact Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)

theorem pos (s : SumData X Y q Q h) : 0 < h := by
  obtain ⟨j,rfl⟩ := s.dyadic
  positivity

theorem qpos (s : SumData X Y q Q h) (hx : 0 < X) : 0 < Q := by
  rw [← s.total,← s.even.pow_abs]
  exact mul_pos hx (pow_pos (abs_pos.mpr s.nz) _)

theorem ratio_val (s : SumData X Y q Q h) (hx : 0 < X) (hy : 0 < Y)
    (p : ℕ) [Fact p.Prime] :
    padicValRat p Y = padicValRat p X + h*padicValRat p q := by
  have nq : q ≠ 0 := by
    rintro rfl
    have := s.ratio
    rw [zero_pow s.pos.ne',mul_zero] at this
    exact hy.ne this
  rw [← s.ratio,padicValRat.mul hx.ne' (pow_ne_zero _ nq),padicValRat.pow]

theorem total_val (s : SumData X Y q Q h) (hx : 0 < X) (p : ℕ) [Fact p.Prime] :
    padicValRat p Q = padicValRat p X + h*padicValRat p (1+q) := by
  rw [← s.total,padicValRat.mul hx.ne' (pow_ne_zero _ s.nz),padicValRat.pow]

theorem lower (s : SumData X Y q Q h) (hx : 0 < X) (hy : 0 < Y)
    (p : ℕ) [Fact p.Prime] :
    min (padicValRat p X) (padicValRat p Y) ≤ padicValRat p Q := by
  have l := padicValRat.min_le_padicValRat_add (p := p) s.nz
  rw [padicValRat.one] at l
  rw [s.ratio_val hx hy p,s.total_val hx p]
  rcases le_total 0 (padicValRat p q) with hq|hq
  · rw [min_eq_left hq] at l
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right hq] at l
    exact (min_le_right _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left l (Int.natCast_nonneg h)) _)

theorem exact_val (s : SumData X Y q Q h) (hx : 0 < X) (hy : 0 < Y)
    (p : ℕ) [Fact p.Prime] (diff : padicValRat p X ≠ padicValRat p Y) :
    padicValRat p Q = min (padicValRat p X) (padicValRat p Y) := by
  have neq : padicValRat p 1 ≠ padicValRat p q := by
    intro e
    rw [padicValRat.one] at e
    apply diff
    rw [s.ratio_val hx hy p,← e,mul_zero,add_zero]
  have nq : q ≠ 0 := by rintro rfl; simp at neq
  rw [s.total_val hx p,padicValRat.add_eq_min s.nz one_ne_zero nq neq,padicValRat.one,
    s.ratio_val hx hy p]
  rcases le_total 0 (padicValRat p q) with hq|hq
  · rw [min_eq_left hq,mul_zero,add_zero,min_eq_left (le_add_of_nonneg_right (by positivity))]
  · rw [min_eq_right hq,min_eq_right (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hq))]

theorem ratio_le (s : SumData X Y q Q h) (hx : 0 < X) : |q| ≤ 1 := by
  by_contra! hq
  have : 1 < q^h := by rw [← s.even.pow_abs]; exact one_lt_pow₀ hq s.pos.ne'
  exact s.order.not_gt (s.ratio ▸ (lt_mul_of_one_lt_right hx this))

theorem same (s : SumData X Y q Q h) (hx : 0 < X) (e : Y = X) : q = 1 := by
  have u : |q|^h = 1^h := by
    rw [s.even.pow_abs,one_pow]
    exact mul_left_cancel₀ hx.ne' (by rw [s.ratio,e,mul_one])
  have v := (pow_left_inj₀ (abs_nonneg _) zero_le_one s.pos.ne').mp u
  rcases abs_choice q with a|a
  · exact a.symm.trans v
  · exact (s.nz (by linarith)).elim

end SumData

private theorem val_two : padicValRat 2 2 = 1 := by
  simpa using (show padicValRat 2 (2:ℕ) = 1 by
    rw [padicValRat.of_nat,padicValNat.self (by decide : 1 < 2)]; rfl)

/-- Once 1+q has positive valuation, 1-q does too. -/
private theorem complement {u : ℚ} (hu : 1-u ≠ 0)
    (v : 1 ≤ padicValRat 2 (1+u)) : 1 ≤ padicValRat 2 (1-u) := by
  have e : (2:ℚ) + -(1+u) = 1-u := by ring
  have h := padicValRat.min_le_padicValRat_add (p := 2) (e ▸ hu : 2 + -(1+u) ≠ 0)
  rw [e,val_two,padicValRat.neg] at h
  exact (le_min le_rfl v).trans h

/-- Each further squaring contributes at least one factor of 2. -/
private theorem lift_two {q : ℚ} (j : ℕ) (nz : 1+q ≠ 0) (v : 1 ≤ padicValRat 2 (1+q))
    (ne : q^(2^(j+1) : ℕ) ≠ 1) :
    (↑(j+1:ℕ):ℤ) + padicValRat 2 (1+q) ≤ padicValRat 2 (1-q^(2^(j+1) : ℕ)) := by
  induction j with
  | zero =>
    change q^2 ≠ 1 at ne
    change (1:ℤ) + padicValRat 2 (1+q) ≤ padicValRat 2 (1-q^2)
    have e : (1:ℚ)-q^2 = (1-q)*(1+q) := by ring
    have nd : 1-q ≠ 0 := left_ne_zero_of_mul (e ▸ (sub_ne_zero.mpr (Ne.symm ne)) :
      (1-q)*(1+q) ≠ 0)
    rw [e,padicValRat.mul nd nz]
    exact add_le_add_left (complement nd v) _
  | succ j ih =>
    rw [pow_succ (2:ℕ) (j+1),pow_mul] at ne ⊢
    generalize he : q^(2^(j+1) : ℕ) = u at ne ⊢
    have e : (1:ℚ)-u^2 = (1-u)*(1+u) := by ring
    have prod : (1-u)*(1+u) ≠ 0 := by rw [← e]; exact sub_ne_zero.mpr ne.symm
    have a := left_ne_zero_of_mul prod
    have b := right_ne_zero_of_mul prod
    have prev := ih (by rw [he]; exact (sub_ne_zero.mp a).symm)
    rw [he] at prev
    have next : 1 ≤ padicValRat 2 (1+u) := by
      simpa using complement (u := -u) (by simpa using b)
        (by rw [← sub_eq_add_neg]; omega)
    rw [e,padicValRat.mul a b]
    omega

theorem valuation_bound_explicit : ∃ C : ℕ, C = closeBound + 1080 ∧ ∀ {a b h : ℕ} {X Y q Q : ℚ}, Entry a X → Entry b Y →
    SumData X Y q Q h →
    min (padicValRat 2 Q) (padicValRat 59 Q) ≤ 3*(a:ℤ) + C + h := by
  obtain ⟨C,eqC,hC⟩ := close_bound_explicit
  refine ⟨C+1080,by rw [eqC],?_⟩
  clear eqC
  intro a b h X Y q Q x y s
  have x2 := x.val (p := 2) (.inl rfl)
  have x59 := x.val (p := 59) (.inr rfl)
  by_cases e : padicValRat 2 X = padicValRat 2 Y
  · by_cases r : padicValRat 59 X = padicValRat 59 Y
    · rw [s.total_val x.pos 2]
      rcases s.order.eq_or_lt with same|lt
      · rw [s.same x.pos same,one_add_one_eq_two,val_two,mul_one]
        omega
      by_cases v : 1 ≤ padicValRat 2 (1+q)
      · obtain ⟨j,rfl⟩ := s.dyadic
        have ne : q^(2^(j+1) : ℕ) ≠ 1 := by
          intro h
          have := s.ratio
          rw [h,mul_one] at this
          exact lt.ne this.symm
        have l := lift_two j s.nz v ne
        let d := (padicValRat 2 (1+q)).toNat
        have de : (d:ℤ) = padicValRat 2 (1+q) := by dsimp [d]; omega
        have eq : X-Y = X*(1-q^(2^(j+1) : ℕ)) := by rw [mul_sub,mul_one,s.ratio]
        have hl : (↑(j+1+d:ℕ):ℤ) ≤ padicValRat 2 (X-Y) := by
          rw [eq,padicValRat.mul x.pos.ne' (sub_ne_zero.mpr ne.symm)]
          omega
        have g := hC x y lt e r hl
        rw [pow_add 2 (j+1) d] at g
        have ub : 2^(j+1)*d ≤ 2*a+C :=
          le_trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := d)).le) g
        have cast : (↑(2^(j+1):ℕ):ℤ)*d ≤ 2*(a:ℤ)+C := by exact_mod_cast ub
        rw [← de]
        apply le_add_of_le_of_nonneg _ (by positivity)
        omega
      · have : (h:ℤ)*padicValRat 2 (1+q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
        omega
    · rw [s.exact_val x.pos y.pos 59 r]
      omega
  · rw [s.exact_val x.pos y.pos 2 e]
    omega

/-- Comparison with the larger term. The reciprocal loss is bounded
even when the two radicals have opposite signs. -/
theorem sum_bounds {a b h : ℕ} {X Y q Q : ℚ} (x : Entry a X) (y : Entry b Y)
    (s : SumData X Y q Q h) : Q ≤ X*2^h ∧ X ≤ Q*(1080*h:ℚ)^h := by
  obtain ⟨neg,pos⟩ := abs_le.mp (s.ratio_le x.pos)
  have l : 0 ≤ 1+q := by linarith
  have bound : 1 ≤ (1+q)*(1080*h:ℚ) := by
    rcases s.order.eq_or_lt with same|lt
    · rw [s.same x.pos same]
      have hp : (1:ℚ) ≤ h := by exact_mod_cast s.pos
      linarith
    have low := one_add_mul_le_pow (by linarith : (-2:ℚ) ≤ -(1+q)) h
    rw [show (1:ℚ) + -(1+q) = -q by ring,s.even.neg_pow] at low
    have prod := mul_le_mul_of_nonneg_left low x.pos.le
    apply le_of_mul_le_mul_left _ x.pos
    linarith [x.gap y lt,s.ratio]
  rw [← s.total]
  constructor
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l (by linarith) _) x.pos.le
  · rw [mul_assoc,← mul_pow]
    exact le_mul_of_one_le_right x.pos.le (one_le_pow₀ bound)

theorem sum_near {a h : ℕ} {X Y q Q : ℚ} (x : Entry a X) (s : SumData X Y q Q h)
    (g : Y = X ∨ Y*2^h < X) : X ≤ Q*2^h := by
  have l : 1 ≤ (1+q)*2 := by
    rcases g with g|g
    · rw [s.same x.pos g]; norm_num
    by_contra! hq
    have po : 1 ≤ -q*2 := by linarith
    have u := one_le_pow₀ (n := h) po
    rw [mul_pow,s.even.neg_pow] at u
    have e := le_mul_of_one_le_right x.pos.le u
    rw [← mul_assoc,s.ratio] at e
    exact g.not_ge e
  rw [← s.total,mul_assoc,← mul_pow]
  exact le_mul_of_one_le_right x.pos.le (one_le_pow₀ l)

end ThreeFours.Cancel

/-! Bounds on the size and valuations of a powered target compared with
the one-digit entries in a putative expression. -/
namespace ThreeFours.Cancel
set_option maxRecDepth 8192
local instance scalePrime : Fact (Nat.Prime 59) := ⟨by decide⟩

def Relation (U Q Z : ℚ) : Prop := U = Q*Z ∨ Q = U*Z ∨ Z = U*Q

structure Scale (c L M h : ℕ) (U : ℚ) : Prop where
  two : padicValRat 2 U = M
  other : 1000*(M:ℤ) ≤ padicValRat 59 U
  large : 45*2^h < U
  small : U ≤ (c:ℚ)^M
  depth : L*h ≤ M
  base : 1 ≤ c

def baseBound := 2 * 59^1001 * (354 * Family.modulus).succ

private theorem exponential : ∃ c : ℕ, c = baseBound ∧ 1 ≤ c ∧ ∀ L > 0, Family.N L ≤ c^L := by
  let d := (354 * Family.modulus).succ
  have hd0 : 354 * Family.modulus < d := Nat.lt_succ_self _
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd0
  refine ⟨2 * 59^1001 * d, rfl, Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) hd, ?_⟩
  intro L hl
  obtain ⟨u,_,hu,_,eq⟩ := Family.multiplier L
  have ud : u ≤ d := hu.le.trans hd0.le
  rw [eq,Family.scale,mul_pow,mul_pow,← pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (by omega))) (ud.trans (Nat.le_self_pow hl.ne' _))

theorem scales_explicit : ∃ c : ℕ, c = baseBound ∧ ∀ {L k h : ℕ}, 0 < L → 0 < h →
    Scale c L (L*(2^k*h)) h ((Family.N L:ℚ)^(2^k*h)) := by
  obtain ⟨c,ec,hc,ub⟩ := exponential
  refine ⟨c,ec,?_⟩
  clear ec
  intro L k h hl hh
  have hh' : h ≤ 2^k*h := Nat.le_mul_of_pos_left _ (by positivity)
  have hn := (Family.target hl).large
  refine ⟨?_,?_,?_,?_,Nat.mul_le_mul_left L hh',hc⟩
  · rw [padicValRat.pow,padicValRat.of_nat,← Nat.factorization_def _ Nat.prime_two,
      (Family.valuations L).1]
    push_cast
    ring
  · rw [padicValRat.pow,padicValRat.of_nat,← Nat.factorization_def _ (by decide : Nat.Prime 59),
      (Family.valuations L).2]
    push_cast
    nlinarith
  · have large : 45*2^h < Family.N L^(2^k*h) := by
      calc
        _ < 46^h * 2^h := Nat.mul_lt_mul_of_pos_right
          (lt_of_lt_of_le (by decide : 45 < 46) (Nat.le_self_pow hh.ne' 46)) (by positivity)
        _ = (46*2)^h := (mul_pow ..).symm
        _ ≤ Family.N L^h := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hh'
    exact_mod_cast large
  · rw [pow_mul (c:ℚ) L]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ub L hl) _

namespace Scale
variable {c L M h : ℕ} {U : ℚ}

theorem one (t : Scale c L M h U) : 1 ≤ U := by
  linarith [t.large,one_le_pow₀ (n := h) (by norm_num : (1:ℚ) ≤ 2)]

theorem pos (t : Scale c L M h U) : 0 < U := zero_lt_one.trans_le t.one

end Scale

theorem index_bound_explicit : ∃ C : ℕ, C = (closeBound + 1080) + 1080 ∧ ∀ {a b m c L M h : ℕ} {X Y q Q Z U : ℚ},
    Entry a X → Entry b Y → Entry m Z → SumData X Y q Q h →
    Scale c L M h U → Relation U Q Z → M ≤ 4*(max a m)+C+h := by
  obtain ⟨C,eqC,hC⟩ := valuation_bound_explicit
  refine ⟨C+1080,by rw [eqC],?_⟩
  clear eqC
  intro a b m c L M h X Y q Q Z U x y z s t rel
  have hi := hC x y s
  have z2 := z.val (p := 2) (.inl rfl)
  have z59 := z.val (p := 59) (.inr rfl)
  have u2 := t.two
  have u59 := t.other
  have nq := (s.qpos x.pos).ne'
  rcases rel with eq|eq|eq
  · rw [eq,padicValRat.mul nq z.pos.ne'] at u2 u59
    omega
  · rw [eq,padicValRat.mul t.pos.ne' z.pos.ne',padicValRat.mul t.pos.ne' z.pos.ne'] at hi
    omega
  · have l := s.lower x.pos y.pos 2
    have := (x.val (p := 2) (.inl rfl)).1
    have := (y.val (p := 2) (.inl rfl)).1
    rw [eq,padicValRat.mul t.pos.ne' nq] at z2
    omega

end ThreeFours.Cancel

/-! The largest input dominates every smaller input, even after allowing
for the target and the possible loss from cancellation. -/
namespace ThreeFours.Cancel
open Nat

private theorem segment (j k : ℕ) : j^k*j.factorial ≤ (j+k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private theorem growth {P n h b : ℕ} (hn : 10000 ≤ n) (hp : P^8 < n/2)
    (hh : 16*h ≤ n) (hb : 2*b ≤ n) : P^n * n^h * b.factorial < n.factorial := by
  let j := n/2
  have hj : 0 < j := by dsimp [j]; omega
  have hnj : n ≤ j^2 := by
    have e : n ≤ 2*j+1 := by dsimp [j]; omega
    have t : 3 ≤ j := by dsimp [j]; omega
    nlinarith
  have hlt : P^n*n^h < j^j := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 8 ≠ 0)).mp
    rw [mul_pow,Nat.pow_right_comm P n 8,← pow_mul n h 8,← pow_mul j j 8]
    calc
      _ < j^n * n^(h*8) :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hp (by omega)) (pow_pos (by omega) _)
      _ ≤ j^n * (j^2)^(h*8) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnj _)
      _ = j^(n+2*(h*8)) := by rw [← pow_mul,← pow_add]
      _ ≤ j^(j*8) := Nat.pow_le_pow_right hj (by dsimp [j]; omega)
  calc
    _ < j^j*b.factorial := Nat.mul_lt_mul_of_pos_right hlt (factorial_pos _)
    _ ≤ j^j*j.factorial := Nat.mul_le_mul_left _ (factorial_le (by dsimp [j]; omega))
    _ ≤ (j+j).factorial := segment j j
    _ ≤ n.factorial := factorial_le (by dsimp [j]; omega)

def loss (h : ℕ) : ℚ := (1080*h:ℚ)^h

theorem loss_ge {h : ℕ} (hh : 0 < h) : (2:ℚ)^h ≤ loss h := by
  have : (1:ℚ) ≤ h := by exact_mod_cast hh
  exact pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℚ) ≤ 1080*h) _

def coeff (c : ℕ) := 1080 * c^8 * 1080

private theorem cost {c L M h n : ℕ} {U : ℚ} (t : Scale c L M h U)
    (hn : 0 < n) (hm : M ≤ 8*n) (hh : h ≤ n) :
    1080 * (U * loss h) ≤ (coeff c:ℚ)^n * (n:ℚ)^h := by
  have hc : (1:ℚ) ≤ c := by exact_mod_cast t.base
  have h1 : (1080:ℚ) ≤ 1080^n := by exact_mod_cast Nat.le_self_pow hn.ne' 1080
  have h2 : U ≤ ((c:ℚ)^8)^n := by
    rw [← pow_mul]
    exact t.small.trans (pow_le_pow_right₀ hc hm)
  have h3 : loss h ≤ (1080:ℚ)^n * n^h := by
    unfold loss
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hh)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hh) _) (by positivity) (by positivity)
  have hu := t.pos
  have he : 0 ≤ loss h := by unfold loss; positivity
  calc
    _ ≤ (1080:ℚ)^n * (((c:ℚ)^8)^n * (1080^n * (n:ℚ)^h)) := by gcongr
    _ = _ := by unfold coeff; push_cast; simp only [mul_pow]; ring

structure Dominates (U : ℚ) (h n : ℕ) : Prop where
  large : 10000 ≤ n
  alone : ∀ {X : ℚ}, Entry n X → 45*(U*loss h) < X
  gap : ∀ {X Y : ℚ} {b : ℕ}, Entry n X → Entry b Y → b < n → U*loss h*Y < X

private theorem dominates {c L M h n : ℕ} {U : ℚ} (t : Scale c L M h U)
    (hn : 10000 ≤ n) (hp : (coeff c)^8 < n/2) (hm : M ≤ 8*n) (hh : 16*h ≤ n) :
    Dominates U h n := by
  have hu := t.pos
  have he : 0 ≤ loss h := by unfold loss; positivity
  have main (b : ℕ) (hb : 2*b ≤ n) :
      1080 * (U * loss h) * b.factorial < (n.factorial:ℚ) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (cost t (by omega) hm (by omega)) (Nat.cast_nonneg _)) ?_
    exact_mod_cast growth hn hp hh hb
  refine ⟨hn,?_,?_⟩
  · intro X x
    have := main 0 (by omega)
    rw [factorial_zero, Nat.cast_one, mul_one] at this
    linarith [(x.big (by omega)).2.2.2.1, x.pos]
  · intro X Y b x y lt
    obtain ⟨_,w,_,lo,_⟩ := x.big (by omega)
    have bd := main b (big_gap w y (by omega) lt)
    have ly := mul_le_mul_of_nonneg_left y.bounds.2.1 (mul_nonneg hu.le he)
    linarith [x.pos]

private theorem numerical {h n M C d : ℕ} (u : M ≤ 4*n+C+h)
    (l : 100*h+(2*C+8*d+50000) ≤ M) :
    10000 ≤ n ∧ d < n/2 ∧ M ≤ 8*n ∧ 16*h ≤ n := by omega

noncomputable def gapBound (c : ℕ) := 100+2*((closeBound+1080)+1080)+8*(coeff c)^8+50000

theorem explicit_gap (c : ℕ) {L : ℕ} (bound : gapBound c ≤ L) :
    ∀ {M h a b m : ℕ} {X Y q Q Z U : ℚ},
    Entry a X → Entry b Y → Entry m Z → SumData X Y q Q h →
    Scale c L M h U → Relation U Q Z → Dominates U h (max a m) := by
  obtain ⟨C,eqC,hC⟩ := index_bound_explicit
  have hL : 100+2*C+8*(coeff c)^8+50000 ≤ L := by rw [eqC]; exact bound
  clear eqC bound
  intro M h a b m X Y q Q Z U x y z s t rel
  have ub := hC x y z s t rel
  have lb : 100*h+(2*C+8*(coeff c)^8+50000) ≤ M := by
    calc
      _ ≤ 100*h+(2*C+8*(coeff c)^8+50000)*h :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ s.pos) _
      _ = (100+2*C+8*(coeff c)^8+50000)*h := by ring
      _ ≤ L*h := Nat.mul_le_mul_right _ hL
      _ ≤ _ := t.depth
  obtain ⟨hn,hp,hm,hh⟩ := numerical ub lb
  exact dominates t hn hp hm hh

end ThreeFours.Cancel

/-! No product or quotient with the powered sum can equal a sufficiently
late powered target. The last case has a factorial and a subfactorial
at the same input. -/
namespace ThreeFours.Cancel
local instance relPrime : Fact (Nat.Prime 59) := ⟨by decide⟩
local notation "D" => numDerangements

variable {a b m c L M h : ℕ} {X Y q Q Z U : ℚ}

private theorem same_input (x : Entry a X) (y : Entry a Y) (z : Entry a Z)
    (s : SumData X Y q Q h) (t : Scale c L M h U) (ha : 10000 ≤ a)
    (hl : 0 < L) (lt : Y < X) (eq : Z = U*Q) : False := by
  obtain ⟨xf,yd⟩ := x.same y (by omega) lt
  have f : (↑(a/2:ℕ):ℤ) ≤ padicValRat 2 X := by
    rw [xf,padicValRat.of_nat]
    exact_mod_cast fact2 a
  have d : 4*padicValRat 2 Y ≤ (a:ℤ)+8 := by
    rw [yd,padicValRat.of_nat]
    exact_mod_cast der_low (show 6 ≤ a by omega)
  have vf : padicValRat 2 Y < padicValRat 2 X := by omega
  have vq := s.exact_val x.pos y.pos 2 vf.ne'
  rw [min_eq_right vf.le] at vq
  have v (p : ℕ) [Fact (Nat.Prime p)] : padicValRat p Z =
      padicValRat p U + padicValRat p Q := by
    rw [eq,padicValRat.mul t.pos.ne' (s.qpos x.pos).ne']
  have v2 := v 2
  rw [vq,t.two] at v2
  have mp : 0 < M := (Nat.mul_pos hl s.pos).trans_le t.depth
  have zx : Z = X := by
    rcases (z.big (by omega)).2.2.1 with e|e
    · exact e.trans xf.symm
    rw [e.trans yd.symm] at v2
    omega
  have v59 := v 59
  have zl := (z.val (p := 59) (.inr rfl)).2
  have lo := t.other
  have ql := s.lower x.pos y.pos 59
  have xl := (x.val (p := 59) (.inr rfl)).1
  have yl := (y.val (p := 59) (.inr rfl)).1
  rw [zx] at v2
  omega

private theorem eq_index (x : Entry a X) (z : Entry m Z) (d : Dominates U h (max a m))
    (xz : X ≤ U*loss h*Z) (zx : Z ≤ U*loss h*X) : a = m := by
  rcases lt_trichotomy a m with lt|eq|lt
  · rw [max_eq_right lt.le] at d
    exact (zx.not_gt (d.gap z x lt)).elim
  · exact eq
  · rw [max_eq_left lt.le] at d
    exact (xz.not_gt (d.gap x z lt)).elim

private theorem no_ratio (x : Entry a X) (y : Entry b Y) (z : Entry a Z)
    (s : SumData X Y q Q h) (t : Scale c L M h U) (hl : 0 < L)
    (d : Dominates U h a) (rel : Q = U*Z ∨ Z = U*Q) : False := by
  have ha := d.large
  have bx := x.big (by omega)
  have bz := z.big (by omega)
  rcases rel with eq|eq
  · have xz : X ≤ 3*Z := bx.2.2.2.2.trans bz.2.2.2.1
    have u := mul_lt_mul_of_pos_right t.large z.pos
    have g := mul_le_mul_of_nonneg_right xz (show (0:ℚ) ≤ 2^h by positivity)
    linarith [(sum_bounds x y s).1, s.qpos x.pos]
  · suffices near : Y = X ∨ Y*2^h < X by
      have zx : Z ≤ 3*X := bz.2.2.2.2.trans bx.2.2.2.1
      have u := mul_lt_mul_of_pos_right t.large (s.qpos x.pos)
      linarith [sum_near x s near,z.pos]
    rcases s.order.eq_or_lt with same|lt
    · exact Or.inl same
    rcases (x.index_le y s.order).lt_or_eq with g|e
    · right
      have g1 := (loss_ge s.pos).trans (le_mul_of_one_le_left
        (by unfold loss; positivity) t.one)
      rw [mul_comm]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right g1 y.pos.le) (d.gap x y g)
    · subst b
      exact (same_input x y z s t ha hl lt eq).elim

theorem no_relation (x : Entry a X) (y : Entry b Y) (z : Entry m Z)
    (s : SumData X Y q Q h) (t : Scale c L M h U) (hl : 0 < L)
    (d : Dominates U h (max a m)) (rel : Relation U Q Z) : False := by
  obtain ⟨le,ge⟩ := sum_bounds x y s
  change X ≤ Q * loss h at ge
  have he : 0 ≤ loss h := by unfold loss; positivity
  have qp := s.qpos x.pos
  rcases rel with eq|ratio
  · rcases le_total m a with l|l
    · rw [max_eq_left l] at d
      have u := d.alone x
      rw [eq] at u
      linarith [mul_le_mul_of_nonneg_right z.bounds.1 (mul_nonneg qp.le he)]
    · rw [max_eq_right l] at d
      have u := d.alone z
      rw [eq] at u
      have lq : 1 ≤ 45*(Q * loss h) := by linarith [x.bounds.1]
      linarith [mul_le_mul_of_nonneg_right lq z.pos.le]
  · have sides : Q ≤ U*Z ∧ Z ≤ U*Q := by
      rcases ratio with eq|eq
      · exact ⟨eq.le, (le_mul_of_one_le_left z.pos.le t.one).trans
          (eq.symm.le.trans (le_mul_of_one_le_left qp.le t.one))⟩
      · exact ⟨(le_mul_of_one_le_left qp.le t.one).trans
          (eq.symm.le.trans (le_mul_of_one_le_left z.pos.le t.one)),eq.le⟩
    have xz : X ≤ U*loss h*Z := by
      linarith [mul_le_mul_of_nonneg_right sides.1 he]
    have zx : Z ≤ U*loss h*X := by
      have lq := le.trans (mul_le_mul_of_nonneg_left (loss_ge s.pos) x.pos.le)
      linarith [sides.2,mul_le_mul_of_nonneg_left lq t.pos.le]
    obtain rfl := eq_index x z d xz zx
    rw [max_self] at d
    exact no_ratio x y z s t hl d ratio

end ThreeFours.Cancel

/-! ## The final additive operation with real inputs -/

/-! Reduction of a nonnegative rational in ℝ modulo a prime. We use
an explicit denominator witness to never reduce a nonunit denominator. -/

namespace ThreeFours

def ModAt (p : ℕ) (x : ℝ) (r : ZMod p) : Prop :=
  ∃ a b : ℕ, (b : ZMod p) ≠ 0 ∧ x*b = a ∧ r*b = a

namespace ModAt
variable {p : ℕ} [Fact p.Prime] {x y : ℝ} {r s : ZMod p}

theorem nat (p : ℕ) [Fact p.Prime] (n : ℕ) : ModAt p n n :=
  ⟨n,1,by simp,by simp,by simp⟩

theorem unique (h : ModAt p x r) (g : ModAt p x s) : r = s := by
  obtain ⟨a,b,hb,e,er⟩ := h
  obtain ⟨c,d,hd,f,es⟩ := g
  have he : a*d = c*b := by
    have hh : (a:ℝ)*d = (c:ℝ)*b := by rw [← e,← f]; ring
    exact_mod_cast hh
  have eq := congrArg (fun z : ℕ => (z:ZMod p)) he
  simp only [Nat.cast_mul] at eq
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  rw [← mul_assoc,er,eq,← es]
  ring

theorem add (h : ModAt p x r) (g : ModAt p y s) : ModAt p (x+y) (r+s) := by
  obtain ⟨a,b,hb,e,er⟩ := h
  obtain ⟨c,d,hd,f,es⟩ := g
  refine ⟨a*d+c*b,b*d,by rw [Nat.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · push_cast
    rw [← e,← f]
    ring
  · simp only [Nat.cast_mul,Nat.cast_add]
    rw [← er,← es]
    ring

theorem mul (h : ModAt p x r) (g : ModAt p y s) : ModAt p (x*y) (r*s) := by
  obtain ⟨a,b,hb,e,er⟩ := h
  obtain ⟨c,d,hd,f,es⟩ := g
  refine ⟨a*c,b*d,by rw [Nat.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · simp only [Nat.cast_mul]
    rw [← e,← f]
    ring
  · simp only [Nat.cast_mul]
    rw [← er,← es]
    ring

theorem square (h : ModAt p x r) : ModAt p (x^2) (r^2) := by
  simpa only [sq] using h.mul h

end ModAt

/-- After j squarings of T + √A we store the rational part and the
square of the irrational part. The same recurrence works modulo p. -/
def quad {R : Type*} [CommSemiring R] (T A : R) : ℕ → R × R
  | 0 => (T,A)
  | j+1 => let (u,v) := quad T A j
           (u^2+v,4*u^2*v)

theorem ModAt.quad_pair {p : ℕ} [Fact p.Prime] {x y : ℝ} {r s : ZMod p}
    (h : ModAt p x r) (g : ModAt p y s) (j : ℕ) :
    ModAt p (quad x y j).1 (quad r s j).1 ∧ ModAt p (quad x y j).2 (quad r s j).2 := by
  induction j with
  | zero => exact ⟨h,g⟩
  | succ j ih =>
    have four : ModAt p 4 4 := by simpa using ModAt.nat p 4
    exact ⟨ih.1.square.add ih.2,(four.mul ih.1.square).mul ih.2⟩

end ThreeFours

/-! A two-prime obstruction to quadratic cancellation. -/
namespace ThreeFours

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 109) := ⟨by decide⟩

private def Allowed (a : ZMod 109) : Prop :=
  a ≠ 45 ∧ a ≠ 63 ∧ a ≠ 46 ∧ a ≠ 64

private theorem seed_residues {x : ℝ} (h : Seed x) :
    ∃ r : ZMod 59, ∃ s : ZMod 109, ModAt 59 x r ∧ ModAt 109 x s ∧
      Allowed s ∧ (r = 0 → s = 0) := by
  rcases h with ⟨n,hn,rfl⟩|rfl|rfl|rfl
  · refine ⟨n,n,ModAt.nat _ _,ModAt.nat _ _,?_,?_⟩
    · have a := hn.avoids109
      unfold Allowed
      refine ⟨?_,?_,?_,?_⟩ <;> intro e <;> apply_fun ZMod.val at e <;>
        rw [ZMod.val_natCast] at e
      · exact a.1 (e.trans (by decide))
      · exact a.2.1 (e.trans (by decide))
      · exact a.2.2.1 (e.trans (by decide))
      · exact a.2.2.2 (e.trans (by decide))
    · rw [ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
      exact hn.dvd109
  · exact ⟨24,44,⟨2,5,by decide,by norm_num,by decide⟩,
      ⟨2,5,by decide,by norm_num,by decide⟩,by unfold Allowed; decide,by decide⟩
  · exact ⟨7,61,⟨4,9,by decide,by norm_num,by decide⟩,
      ⟨4,9,by decide,by norm_num,by decide⟩,by unfold Allowed; decide,by decide⟩
  · exact ⟨40,37,⟨2,3,by decide,by norm_num,by decide⟩,
      ⟨2,3,by decide,by norm_num,by decide⟩,by unfold Allowed; decide,by decide⟩

/-- Two residues exchanged by squaring. -/
def Cycle109 (t : ZMod 109) : Prop := t = 45 ∨ t = 63

theorem Cycle109.sq {t : ZMod 109} (ht : Cycle109 t) : Cycle109 (t^2) := by
  rcases ht with rfl|rfl <;> unfold Cycle109 <;> decide

theorem Cycle109.no_one {T : ℕ} (ht : Cycle109 T) (h : Writes 1 T) : False := by
  obtain ⟨_,u,_,eu,hu,_⟩ := seed_residues
    (show Seed T from Or.inl ⟨T,h.oneShape.natural,rfl⟩)
  rw [(ModAt.nat _ _).unique eu] at ht
  exact ht.elim hu.1 hu.2.1

private def Safe (u v : ZMod 109) : Prop :=
  u ≠ 0 ∧ u^2+v ≠ 0 ∧ (v = 0 → Cycle109 u)

/-- If a square step created a zero real part on the following step,
(v + 3u²)² = 8u⁴ would make 8 a square modulo 109. -/
private theorem Safe.step {u v : ZMod 109} (h : Safe u v) :
    Safe (u^2+v) (4*u^2*v) := by
  obtain ⟨hu,hn,hv⟩ := h
  refine ⟨hn,?_,?_⟩
  · intro e
    have ns : ∀ i : ZMod 109, i^2 ≠ 8 := by decide +kernel
    apply ns ((v+3*u^2)/u^2)
    rw [div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hu))]
    linear_combination e
  · intro hz
    have ev := (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (by decide) (pow_ne_zero 2 hu))
    rw [ev,add_zero]
    exact (hv ev).sq

private theorem safe_iter {t a : ZMod 109} (ht : Cycle109 t) (ha : Allowed a)
    (j : ℕ) : Safe (quad t a j).1 (quad t a j).2 := by
  induction j with
  | zero =>
    change Safe t a
    refine ⟨?_,?_,fun _ => ht⟩
    · rcases ht with rfl|rfl <;> decide
    · intro e
      have eq : a = -(t^2) := eq_neg_of_add_eq_zero_right e
      rcases ht with rfl|rfl
      · exact ha.2.2.1 (eq.trans (by decide))
      · exact ha.2.2.2 (eq.trans (by decide))
  | succ j ih => exact ih.step

private theorem quad_zero (a : ZMod 59) {j : ℕ} (hj : 0 < j) :
    (quad 0 a j).2 = 0 := by
  induction j, hj using Nat.le_induction with
  | base => simp [quad]
  | succ j _ ih => simp only [quad,ih,mul_zero]

/-- At every positive squaring depth, A, U and B cannot simultaneously
be rational magnitudes from one 4 if (U,B) is the iterated pair. -/
theorem no_quad_seeds {T j : ℕ} {A : ℝ} (ht : 59 ∣ T) (hc : Cycle109 T)
    (hj : 0 < j) (ha : Seed A) (hu : Seed (quad (T:ℝ) A j).1)
    (hb : Seed (quad (T:ℝ) A j).2) : False := by
  obtain ⟨a,b,ea,eb,ha',_⟩ := seed_residues ha
  obtain ⟨_,u,_,eu,hu',_⟩ := seed_residues hu
  obtain ⟨c,d,ec,ed,_,cd⟩ := seed_residues hb
  have t0 : (T:ZMod 59) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ht
  have first := (ModAt.nat 59 T).quad_pair ea j
  have second := (ModAt.nat 109 T).quad_pair eb j
  have cz : c = 0 := by
    rw [ec.unique first.2,t0,quad_zero a hj]
  have dz : (quad (T:ZMod 109) b j).2 = 0 := (second.2.unique ed).trans (cd cz)
  have cycle := (safe_iter hc ha' j).2.2 dz
  rw [← eu.unique second.1] at cycle
  exact cycle.elim hu'.1 hu'.2.1

end ThreeFours

namespace ThreeFours
namespace DyadicRoot

variable {x u v : ℝ} {T s : ℕ}

private theorem detected {y z : ℝ} (hy : Radical y) (hz : Radical z)
    (det : radicalTrace (y / z) ≠ 0) : ∃ c : ℚ, c ≠ 0 ∧ y = (c:ℝ)*z := by
  have nz : z ≠ 0 := fun h => det (by simp [h])
  have : ¬Irrational (y/z) := fun hi => det ((hy.div hz).trace_zero hi)
  obtain ⟨c,hc⟩ := not_not.mp this
  rw [← hc,radicalTrace_rat] at det
  exact ⟨c,det,(div_eq_iff nz).mp hc.symm⟩

private theorem contributor (h : DyadicRoot x) (hi : Irrational x)
    (hT : 0 < T) (hu : Radical u) (hv : Radical v)
    (e : ((T:ℝ)+x)^s = u+v) {j : ℕ} (hj : j ≤ s) :
    (∃ p : ℚ, p ≠ 0 ∧ u = (p:ℝ)*x^j) ∨ (∃ p : ℚ, p ≠ 0 ∧ v = (p:ℝ)*x^j) := by
  have ht := h.trace_pos hi hT hj
  rw [e,add_div,map_add] at ht
  by_cases a : radicalTrace (u / x^j) = 0
  · rw [a,zero_add] at ht
    exact .inr (detected hv (h.radical.pow j) ht.ne')
  · exact .inl (detected hu (h.radical.pow j) a)

/-- One term must be rational and the other a nonzero rational multiple
of x. We can put them in this order by switching the two summands. -/
theorem split_sum (h : DyadicRoot x) (hi : Irrational x)
    (hT : 0 < T) (hu : Radical u) (hv : Radical v)
    (e : ((T:ℝ)+x)^s = u+v) (hs : 0 < s) :
    ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧
      ((u = a ∧ v = (b:ℝ)*x) ∨ (v = a ∧ u = (b:ℝ)*x)) := by
  have ca := h.contributor hi hT hu hv e (Nat.zero_le s)
  have cb := h.contributor hi hT hu hv e (show 1 ≤ s from hs)
  simp only [pow_zero,mul_one] at ca
  simp only [pow_one] at cb
  rcases ca with ⟨a,ha,ea⟩|⟨a,ha,ea⟩ <;> rcases cb with ⟨b,hb,eb⟩|⟨b,hb,eb⟩
  · exact ((hi.ratCast_mul hb) ⟨a,ea.symm.trans eb⟩).elim
  · exact ⟨a,b,ha,hb,.inl ⟨ea,eb⟩⟩
  · exact ⟨a,b,ha,hb,.inr ⟨ea,eb⟩⟩
  · exact ((hi.ratCast_mul hb) ⟨a,ea.symm.trans eb⟩).elim

/-- A third independent class would be required if x² were irrational. -/
theorem square_rational (h : DyadicRoot x) (hi : Irrational x)
    (hT : 0 < T) (hu : Radical u) (hv : Radical v)
    (e : ((T:ℝ)+x)^s = u+v) (hs : 2 ≤ s) : ∃ q : ℚ, (q:ℝ) = x^2 := by
  obtain ⟨a,b,_,hb,he⟩ := h.split_sum hi hT hu hv e (by omega)
  have eq : ((T:ℝ)+x)^s = (a:ℝ)+(b:ℝ)*x := by
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    · exact e.trans (add_comm _ _)
  rcases h.contributor hi hT (Radical.rat a) ((Radical.rat b).mul h.radical)
      eq hs with ⟨c,hc,ec⟩|⟨c,hc,ec⟩
  · exact ⟨a/c,by rw [Rat.cast_div,ec,mul_div_cancel_left₀ _ (by exact_mod_cast hc)]⟩
  · have ee : (b:ℝ) = (c:ℝ)*x := by
      apply mul_right_cancel₀ hi.ne_zero
      rw [ec,sq,mul_assoc]
    exact (hi ⟨b/c,by rw [Rat.cast_div,ee,mul_div_cancel_left₀ _ (by exact_mod_cast hc)]⟩).elim

theorem const_unique {a b p q : ℚ} (hi : Irrational x)
    (e : (a:ℝ)+b*x = (p:ℝ)+q*x) : a = p := by
  by_cases h : q = b
  · rw [h] at e
    exact_mod_cast add_right_cancel e
  · exfalso
    apply hi
    refine ⟨(a-p)/(q-b),?_⟩
    rw [Rat.cast_div,Rat.cast_sub,Rat.cast_sub,div_eq_iff (sub_ne_zero.mpr
      (by exact_mod_cast h : (q:ℝ) ≠ b))]
    linarith

end DyadicRoot
end ThreeFours

namespace ThreeFours

/-- Identify the two modular coordinates with the rational part of a power
and the square of its irrational part. -/
theorem quad_coords {x : ℝ} {A : ℚ} (e : (A:ℝ) = x^2) (T j : ℕ) :
    ∃ a b : ℚ, ((T:ℝ)+x)^(2^j : ℕ) = (a:ℝ)+b*x ∧
      (quad (T:ℝ) (x^2) j).1 = (a:ℝ) ∧ (quad (T:ℝ) (x^2) j).2 = ((b:ℝ)*x)^2 := by
  induction j with
  | zero => exact ⟨T,1,by simp,by simp [quad],by simp [quad]⟩
  | succ j ih =>
    obtain ⟨a,b,ha,hb,hc⟩ := ih
    refine ⟨a^2+b^2*A,2*a*b,?_,?_,?_⟩
    · rw [pow_succ (2:ℕ) j,pow_mul,ha]
      push_cast
      rw [e]
      ring
    · simp only [quad,hb,hc]
      push_cast
      rw [e]
      ring
    · simp only [quad,hb,hc]
      push_cast
      ring

theorem quad_nonneg (T : ℕ) (x : ℝ) (j : ℕ) :
    0 ≤ (quad (T:ℝ) (x^2) j).1 ∧ 0 ≤ (quad (T:ℝ) (x^2) j).2 := by
  induction j with
  | zero => exact ⟨Nat.cast_nonneg _,sq_nonneg _⟩
  | succ j ih =>
    simp only [quad]
    exact ⟨add_nonneg (sq_nonneg _) ih.2,mul_nonneg (by positivity) ih.2⟩

/-- The non-rational case of a last addition when the other operand is
an iterated square root of an inner sum. Includes zero intervening roots. -/
theorem no_irrational_inner_sum {T j : ℕ} {x u v : ℝ}
    (ht : 0 < T) (hd : 59 ∣ T) (hc : Cycle109 T)
    (hx : Writes 1 x) (hi : Irrational x) (hu : Writes 1 u) (hv : Writes 1 v)
    (e : ((T:ℝ)+x)^(2^j : ℕ) = u+v) : False := by
  have h := hx.one_dyadic
  obtain ⟨a,b,_,hb,he⟩ := h.split_sum hi ht hu.one_radical hv.one_radical e (by positivity)
  have both : Writes 1 (a:ℝ) ∧ Writes 1 ((b:ℝ)*x) ∧
      ((T:ℝ)+x)^(2^j : ℕ) = (a:ℝ)+b*x := by
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hu,hv,e⟩
    · exact ⟨hv,hu,e.trans (add_comm _ _)⟩
  obtain ⟨wa,wb,eq⟩ := both
  by_cases j0 : j = 0
  · have ee : ((T:ℚ):ℝ)+((1:ℚ):ℝ)*x = (a:ℝ)+b*x := by simpa [j0] using eq
    have ea := DyadicRoot.const_unique hi ee
    apply hc.no_one
    rw [← ea] at wa
    simpa using wa
  have hj : 0 < j := Nat.pos_of_ne_zero j0
  have hs : 2 ≤ 2^j := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  obtain ⟨A,hA⟩ := h.square_rational hi ht hu.one_radical hv.one_radical e hs
  obtain ⟨p,q,hp,ep,eq'⟩ := quad_coords hA T j
  have eap := DyadicRoot.const_unique hi (eq.symm.trans hp)
  subst p
  have ebq := add_left_cancel (eq.symm.trans hp)
  apply no_quad_seeds hd hc hj (hx.oneShape.square_of_irrational hi |>.seed
    (sq_nonneg x) ⟨A,hA⟩)
  · have ha := (quad_nonneg T x j).1
    rw [ep] at ha ⊢
    exact wa.oneShape.seed ha ⟨a,rfl⟩
  · rw [eq',← ebq]
    apply (wb.oneShape.square_of_irrational (hi.ratCast_mul hb)).seed (sq_nonneg _)
    exact ⟨b^2*A,by rw [Rat.cast_mul,Rat.cast_pow,hA,mul_pow]⟩

end ThreeFours

/-! Raise the three irrational one-digit expressions to their first
rational dyadic powers. They all reach that point at the same time. -/
namespace ThreeFours

namespace Cancel
variable {x a b y t : ℝ}

theorem first (w : Writes 1 x) (ix : Irrational x) :
    ∃ j : ℕ, Irrational (x^(2^j : ℕ)) ∧ ∃ q : ℚ, (q:ℝ) = x^(2^(j+1) : ℕ) := by
  obtain ⟨k,hk⟩ := w.one_dyadic
  induction k with
  | zero => simp only [pow_zero,pow_one] at hk; exact (ix hk).elim
  | succ k ih =>
    by_cases ii : Irrational (x^(2^k : ℕ))
    · exact ⟨k,ii,hk⟩
    · exact ih (not_not.mp ii)

theorem strip (w : Writes 1 x) {j : ℕ} (ix : Irrational (x^(2^j : ℕ))) :
    Writes 1 (x^(2^(j+1) : ℕ)) := by
  rw [pow_succ (2:ℕ) j,pow_mul]
  apply Writes.one_square _ ix
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ (2:ℕ) j,pow_mul] at ix ⊢
    have prev : Irrational (x^(2^j : ℕ)) := by
      rintro ⟨q,hq⟩
      exact ix ⟨q^2,by rw [Rat.cast_pow,hq]⟩
    exact (ih prev).one_square prev

private theorem powers (f : Factor x y t) (nt : t ≠ 0) (rt : ∃ q : ℚ, (q:ℝ) = t) (m : ℕ) :
    (∃ p : ℚ, (p:ℝ) = x^m) ↔ (∃ q : ℚ, (q:ℝ) = y^m) := by
  obtain ⟨p,hp⟩ := rt
  exact (f.pow m).rat_iff (pow_ne_zero _ nt) ⟨p^m,by rw [Rat.cast_pow,hp]⟩

private theorem powered_entry {j : ℕ} {X : ℚ} (w : Writes 1 x)
    (ix : Irrational (x^(2^j : ℕ))) (eq : (X:ℝ) = x^(2^(j+1) : ℕ)) :
    ∃ a : ℕ, Entry a X := by
  have pos : 0 < (X:ℝ) := by
    rw [eq,pow_succ (2:ℕ) j,pow_mul]
    exact sq_pos_of_ne_zero ix.ne_zero
  exact entry_of_write (eq.symm ▸ strip w ix) (by exact_mod_cast pos)

theorem rational_relation {Z Q U : ℚ} (f : Factor (Z:ℝ) (Q:ℝ) (U:ℝ))
    (nz : Z ≠ 0) (nq : Q ≠ 0) : Relation U Q Z := by
  rcases f with r|r|r
  · left; rw [mul_comm]; exact_mod_cast r
  · right; right
    exact ((eq_div_iff nq).mp (by exact_mod_cast r : U = Z/Q)).symm
  · right; left
    exact ((eq_div_iff nz).mp (by exact_mod_cast r : U = Q/Z)).symm

theorem ordered (hy : AlignedSum y) :
    ∃ (a b : ℝ) (q : ℚ), Writes 1 a ∧ Writes 1 b ∧ a ≠ 0 ∧ b ≠ 0 ∧
      y = a+b ∧ |b| ≤ |a| ∧ (q:ℝ) = b/a := by
  obtain ⟨_,a,b,ha,hb,ia,ib,e,q,hq⟩ := hy
  rcases le_total |b| |a| with l|l
  · exact ⟨a,b,q⁻¹,ha,hb,ia.ne_zero,ib.ne_zero,e,l,by rw [Rat.cast_inv,hq,inv_div]⟩
  · exact ⟨b,a,q,hb,ha,ib.ne_zero,ia.ne_zero,e.trans (add_comm _ _),l,hq⟩

theorem to_entries {n k : ℕ} (hn : 0 < n) (w : Writes 1 x) (ix : Irrational x)
    (hy : AlignedSum y) (f : Factor x y ((n:ℝ)^(2^k : ℕ))) :
    ∃ (h i j m : ℕ) (X Y q Q Z : ℚ), Entry i X ∧ Entry j Y ∧ Entry m Z ∧
      SumData X Y q Q h ∧ Relation ((n:ℚ)^(2^k*h)) Q Z := by
  obtain ⟨a,b,q,wa,wb,na,nb,e,l,hq⟩ := ordered hy
  have ab : b = a*(q:ℝ) := by rw [hq,mul_div_cancel₀ _ na]
  have ay : y = a*(↑(1+q:ℚ):ℝ) := by rw [Rat.cast_add,Rat.cast_one,mul_add,mul_one,← ab,e]
  have qa : (↑(1+q:ℚ):ℝ) = y/a := by rw [ay,mul_div_cancel_left₀ _ na]
  have n1 := div_ne_zero hy.1.ne_zero na
  have nq : 1+q ≠ 0 := by exact_mod_cast (qa.trans_ne n1)
  have xy := powers f (by positivity) ⟨(n:ℚ)^(2^k : ℕ),by simp⟩
  have ya := powers (show Factor y a (y/a) from .inr (.inl rfl)) n1 ⟨1+q,qa⟩
  have ba := powers (show Factor b a (b/a) from .inr (.inl rfl))
    (div_ne_zero nb na) ⟨q,hq⟩
  obtain ⟨d,prev,Z,ez⟩ := first w ix
  let h := 2^(d+1)
  have iy : Irrational (y^(2^d : ℕ)) := fun r => prev ((xy _).mpr r)
  have ia : Irrational (a^(2^d : ℕ)) := fun r => iy ((ya _).mpr r)
  have ib : Irrational (b^(2^d : ℕ)) := fun r => ia ((ba _).mp r)
  obtain ⟨Q,eq⟩ := (xy h).mp ⟨Z,ez⟩
  obtain ⟨X,ex⟩ := (ya h).mp ⟨Q,eq⟩
  obtain ⟨Y,ey⟩ := (ba h).mpr ⟨X,ex⟩
  obtain ⟨i,u⟩ := powered_entry wa ia ex
  obtain ⟨j,v⟩ := powered_entry wb ib ey
  obtain ⟨m,z⟩ := powered_entry w prev ez
  have ev : Even h := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)
  have s : SumData X Y q Q h := by
    refine ⟨⟨d,rfl⟩,?_,?_,?_,nq⟩
    · have lr : (Y:ℝ) ≤ X := by
        rw [ey,ex,← ev.pow_abs,← ev.pow_abs a]
        exact pow_le_pow_left₀ (abs_nonneg _) l _
      exact_mod_cast lr
    · apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_mul,Rat.cast_pow,ex,ey,ab,mul_pow]
    · apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_mul,Rat.cast_pow,ex,eq,ay,mul_pow]
  refine ⟨h,i,j,m,X,Y,q,Q,Z,u,v,z,s,rational_relation ?_ z.pos.ne' (s.qpos u.pos).ne'⟩
  rw [ez,eq,Rat.cast_pow,Rat.cast_natCast,pow_mul (n:ℝ) (2^k) h]
  exact f.pow h

end Cancel

end ThreeFours

/-! ## Disjointness for the aligned sums at an explicit index -/

/-! A concrete index for the written argument. The iterates are never
expanded. All estimates on them use monotonicity of factorial. -/
namespace ThreeFours
set_option maxRecDepth 8192
open Nat

/-- Iterate factorial starting at 4. -/
noncomputable def A (k : ℕ) : ℕ :=
  Classical.choose (show ∃ x : ℕ, x = Nat.factorial^[k] 4 from ⟨_,rfl⟩)

theorem A_eq (k : ℕ) : A k = Nat.factorial^[k] 4 :=
  Classical.choose_spec (show ∃ x : ℕ, x = Nat.factorial^[k] 4 from ⟨_,rfl⟩)

theorem A_succ (k : ℕ) : A (k+1) = (A k).factorial := by
  rw [A_eq,A_eq,Function.iterate_succ_apply']

theorem A_mono : Monotone A :=
  monotone_nat_of_le_succ (fun i => by rw [A_succ]; exact Nat.self_le_factorial _)

private theorem A_two : 600001 ≤ A 2 := by rw [A_eq]; decide

namespace Cancel

private theorem large_factorial {n : ℕ} (h : 9 ≤ n) : 10000*n ≤ n.factorial := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have g : 10000 ≤ j.factorial := le_trans (show 10000 ≤ Nat.factorial 8 by decide)
    (Nat.factorial_le (by omega))
  rw [factorial_succ, mul_comm 10000]
  exact Nat.mul_le_mul_left _ g

theorem closeBound_le : closeBound ≤ 1080 * A 5 := by
  have lg : 134217728 ≤ A 2 := by rw [A_eq]; decide +kernel
  have v := Nat.factorial_le (show 10000 ≤ A 2 by omega)
  have f := large_factorial (n:=A 3) (le_trans (by omega : 9 ≤ A 2) (A_mono (by decide)))
  have l := A_mono (by decide : 2 ≤ 3)
  have u := A_mono (by decide : 4 ≤ 5)
  rw [← A_succ] at v f
  change (10000:ℕ).factorial ≤ A 3 at v
  change 10000 * A 3 ≤ A 4 at f
  rw [closeBound_eq]
  omega


private theorem small_coeff :
    100 + 2*(1080+1080) + 8*(coeff baseBound)^8 + 50000 ≤ A 3 := by
  rw [A_succ 2]
  refine le_trans ?_ (Nat.factorial_le A_two)
  have hp := Nat.factorial_mul_pow_le_factorial (m := 1) (n := 600000)
  exact le_trans (by decide +kernel) hp

private theorem add_bound (c b a k x t : ℕ) (h : c ≤ 1080*a)
    (hb : 100+2*(t+t)+8*b+x ≤ k) (hle : k ≤ a) :
    100+2*((c+t)+t)+8*b+x ≤ 10000*a := by linarith

private theorem gap_aux (c : ℕ)
    (small : 100 + 2*(1080+1080) + 8*(coeff c)^8 + 50000 ≤ A 3) :
    gapBound c ≤ A 6 := by
  have lg := A_two.trans (A_mono (show 2 ≤ 5 by decide))
  rw [A_succ 5]
  refine le_trans (add_bound closeBound ((coeff c)^8) (A 5) (A 3) 50000 1080
      closeBound_le small (A_mono (by decide : 3 ≤ 5))) ?_
  exact (large_factorial (le_trans (by decide : 9 ≤ 600001) lg))

theorem gap_le : gapBound baseBound ≤ A 6 := gap_aux baseBound small_coeff

theorem no_relation_from {L : ℕ} (hL : A 6 ≤ L) {k h a b m : ℕ} {X Y q Q Z : ℚ}
    (x : Entry a X) (y : Entry b Y) (z : Entry m Z) (s : SumData X Y q Q h) :
    ¬Relation ((Family.N L:ℚ)^(2^k*h)) Q Z := by
  have hl : 0 < L := lt_of_lt_of_le (by decide : 0 < 600001)
    (A_two.trans ((A_mono (show 2 ≤ 6 by decide)).trans hL))
  obtain ⟨c,rfl',hc⟩ := scales_explicit
  have bnd : gapBound c ≤ L := by rw [rfl']; exact gap_le.trans hL
  have t := hc (k := k) hl s.pos
  exact fun rel => no_relation x y z s t hl (explicit_gap c bnd x y z s t rel) rel

end Cancel

end ThreeFours
