-- Adapted from @vjeranc, lefttosolve2/open-math-agents PR 368327, Apache 2.0.
import Mathlib
import Math.Shared.CollatzStaircase.Checks

/-!
Inverse Collatz reachability via weighted staircases

The weights in a rectangle are 2^r * 3^s. The relation E records twice
the weight of a downset. Its two strip constructors let us remove a full
row or column. Its two other constructors enlarge the available rectangle.
E.path turns a representation into a path. Working over the integers
allows the same proof to cover the plus sign on the negative half-line.

For X one less than the recorded weight, the two real coordinates are
X / 3^i and X / 2^(j+1). We record the same two quotients modulo 32 and
81 respectively. A cell of the grid carries a mask of 16 * 54 possible
pairs of unit residues. Bit 54*u + v corresponds to uv u and vv v.

The modules in CollatzStaircase/ construct the grid and the residue
maps, iterate deletion of unsupported states, then check every retained
state. The arguments below prove that those checks suffice for all offsets.
See CollatzStaircase/README.md for the construction and a worked example.

The key results are staircase, E.path, ratios, and walk_of_same_sign.
-/
namespace Stair

def U (p t : ℕ) := if p = 3 then uv (t / 54) else vv (t % 54)
def M (p : ℕ) := if p = 3 then 32 else 81
abbrev prime (p : ℕ) := p = 3 ∨ p = 2
def other (p : ℕ) := 5 - p
lemma other_prime {p} (hp : prime p) : prime (other p) := by
  rcases hp with rfl | rfl <;> decide
lemma other_other {p} (hp : prime p) : other (other p) = p := by
  rcases hp with rfl | rfl <;> decide

def turn (p t z : ℕ) : Bool :=
  decide (z < 864 ∧ U p z = p * U p t % M p ∧ U (other p) z = U (other p) t)

def liftOK (p t z : ℕ) : Bool :=
  decide (z < 864 ∧ U (other p) z = U (other p) t)

def splitOK (p t z : ℕ) : Bool :=
  if p = 3 then
    liftOK p t z && liftOK p t (z+432) &&
    decide (U p t = (2 * U p z + 1) % 32 ∧ U p (z+432) % 32 = (U p z + 16) % 32)
  else
    liftOK p t z && liftOK p t (z+18) && liftOK p t (z+36) &&
    decide (U p t = (3 * U p z + 1) % 81 ∧
      (U p (z+18) % 81 = (U p z + 27) % 81 ∧ U p (z+36) % 81 = (U p z + 54) % 81 ∨
       U p (z+18) % 81 = (U p z + 54) % 81 ∧ U p (z+36) % 81 = (U p z + 27) % 81))

def validate (ds : List (ℕ × ℕ × ℕ)) (f : ℕ → ℕ → Bool) :=
  allN (fun t => ds.all (fun d => !(d.1.testBit t) || f t (d.2.1 + (t - d.2.2)))) 864

lemma pull_spec {ds f w t} (ht : t < 864) (hf : validate ds f = true)
    (h : (pull ds w).testBit t = true) : ∃ z, f t z = true ∧ w.testBit z = true := by
  have ha := allN_spec hf ht
  clear hf
  induction ds with
  | nil => simp [pull] at h
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ha
    simp only [pull, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, _, h2⟩ | h
    · exact ⟨_, by simpa [h1] using ha.1, h2⟩
    exact ih h ha.2

set_option maxHeartbeats 0 in
lemma rot_spec {p t w} (hp : prime p) (ht : t < 864) (h : (rot p w).testBit t = true) :
    ∃ z, turn p t z = true ∧ w.testBit z = true := by
  rcases hp with rfl | rfl
  · exact pull_spec ht (show validate up (turn 3) = true by decide +kernel) h
  · exact pull_spec ht (show validate vp (turn 2) = true by decide +kernel) h

set_option maxHeartbeats 0 in
lemma cut_spec {p t w} (hp : prime p) (ht : t < 864) (h : (cut p w).testBit t = true) :
    ∃ z, splitOK p t z = true ∧ w.testBit z = true ∧
      (if p = 3 then w.testBit (z+432) = true
       else w.testBit (z+18) = true ∧ w.testBit (z+36) = true) := by
  rcases hp with rfl | rfl
  · obtain ⟨z,hz,hb⟩ := pull_spec ht (show validate uc (splitOK 3) = true by decide +kernel)
      (w := w &&& (w >>> 432)) h
    exact ⟨z,hz,by simpa [Nat.add_comm] using hb⟩
  · obtain ⟨z,hz,hb⟩ := pull_spec ht (show validate vc (splitOK 2) = true by decide +kernel)
      (w := w &&& (w >>> 18) &&& (w >>> 36)) h
    exact ⟨z,hz,by simpa [Nat.add_comm, and_assoc] using hb⟩

lemma meet_spec {f n t} (h : (meet f n).testBit t = true) {i : ℕ} (hi : i ≤ n) :
    (f i).testBit t = true := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ n ih =>
    simp only [meet, Nat.testBit_and, Bool.and_eq_true] at h
    obtain rfl | hl := Nat.eq_or_lt_of_le hi
    · exact h.1
    exact ih h.2 (by omega)

/- A staircase has value twice its weight. The positive integer tracked
   in a bin is one less than that value. -/
inductive E : ℕ → ℕ → ℕ → Prop where
  | start : E 1 2 0
  | up {a b d} : E a b d → E (3*a) b d
  | right {a b d} : E a b d → E a (2*b) d
  | col {a b d} : E a b d → E a (2*b) (a + 2*d - 1)
  | row {a b d} : E a b d → E (3*a) b (b + 3*d - 2)

def Dir (p a b x : ℕ) := if p = 3 then E a b (x+1) else E b a (x+1)
def cap (p a : ℕ) := ∃ i : ℕ, a = p ^ i
def tag (p a x t : ℕ) := x ≡ a * U p t [MOD M p]
def lim (p : ℕ) := if p = 3 then 234 else 286
def bin (p a x r : ℕ) := grid p r * a ≤ den p * x ∧ den p * x < grid p (r+1) * a

structure At (p a x r t : ℕ) : Prop where
  power : cap p a
  interval : bin p a x r
  residue : tag p a x t

lemma flip {p a b x} (hp : prime p) : Dir (other p) b a x ↔ Dir p a b x := by
  rcases hp with rfl | rfl <;> simp [Dir, other]

lemma grow {p a b x} (hp : prime p) (h : Dir p a b x) : Dir p (p*a) b x := by
  rcases hp with rfl | rfl
  · exact E.up h
  · exact E.right h

lemma addStrip {p a b x} (hp : prime p) (h : Dir p a b x) :
    Dir p a (other p * b) (a + other p * x) := by
  rcases hp with rfl | rfl
  · change E a (2*b) (a + 2*x + 1)
    convert E.col h using 1
    omega
  · change E (3*b) a (a + 3*x + 1)
    convert E.row h using 1
    omega

lemma cap.split {p a} (ha : cap p a) (h : 1 < a) : ∃ c, a = p*c ∧ cap p c := by
  obtain ⟨i,rfl⟩ := ha
  cases i with
  | zero => simp at h
  | succ i => exact ⟨_, pow_succ' _ _, i, rfl⟩

lemma cap.pos {p a} (ha : cap p a) (hp : prime p) : 0 < a := by
  obtain ⟨i,rfl⟩ := ha
  have : 0 < p := by rcases hp with rfl | rfl <;> decide
  positivity

lemma cap.dvd {p a} (ha : cap p a) (hp : prime p) (h : 120 ≤ a ∨ M (other p) ≤ a) :
    M (other p) ∣ a := by
  obtain ⟨i,rfl⟩ := ha
  rcases hp with rfl | rfl
  · change 3^4 ∣ 3^i
    apply pow_dvd_pow
    by_contra! hi
    interval_cases i <;> norm_num [M,other] at h
  · change 2^5 ∣ 2^i
    apply pow_dvd_pow
    by_contra! hi
    interval_cases i <;> norm_num [M,other] at h

lemma cap.inv {p a} (ha : cap p a) (hp : prime p) : ∃ c, a*c ≡ 1 [MOD M p] := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨b,hb⟩ : ∃ b, p*b ≡ 1 [MOD M p] := by
    rcases hp with rfl | rfl
    · exact ⟨11, by decide⟩
    · exact ⟨41, by decide⟩
  exact ⟨b^i, by rw [← mul_pow]; simpa using hb.pow i⟩

lemma tag.inv {p a x t c} (hc : a*c ≡ 1 [MOD M p]) :
    tag p a x t ↔ x*c ≡ U p t [MOD M p] := by
  constructor
  · intro h
    have e := Nat.ModEq.mul_right c h
    rw [mul_right_comm] at e
    exact e.trans (by simpa using hc.mul_right (U p t))
  · intro h
    have e := h.mul_left a
    rw [mul_left_comm a x, mul_comm x, mul_assoc] at e
    exact (show x ≡ a * (c*x) [MOD M p] by
      rw [← mul_assoc]; simpa using (hc.mul_right x).symm).trans (by simpa [mul_comm] using e)

lemma lift_tags {p a b x z t w} (hp : prime p) (ha : cap p a)
    (hd : M (other p) ∣ a) (ht : tag p a x t) (hs : tag (other p) (other p * b) x t)
    (hz : splitOK p t z = true) (h0 : Nat.testBit w z = true)
    (h1 : if p = 3 then w.testBit (z+432) = true
       else w.testBit (z+18) = true ∧ w.testBit (z+36) = true)
    (hle : a ≤ x) :
    ∃ y u, x = a + other p*y ∧ u < 864 ∧ tag p a y u ∧ tag (other p) b y u ∧
        w.testBit u = true := by
  obtain ⟨c,hc⟩ := ha.inv hp
  have hx : x % other p = a % other p := by
    unfold tag at ht
    rcases hp with rfl | rfl <;>
      simp only [splitOK, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        show (2:ℕ) ≠ 3 by decide] at hz <;>
      simp only [other, Nat.reduceSub, M, ↓reduceIte, show (2:ℕ) ≠ 3 by decide,
        Nat.ModEq] at ht ⊢
    · rw [hz.2.1, Nat.mul_mod_mod, mul_add, mul_one, mul_left_comm] at ht
      omega
    · rw [hz.2.1, Nat.mul_mod_mod, mul_add, mul_one, mul_left_comm] at ht
      omega
  obtain ⟨y,rfl⟩ : ∃ y, x = a + other p * y := by
    use (x-a) / other p
    rcases hp with rfl | rfl <;> norm_num [other] at * <;> omega
  have aux {u} (hu : liftOK p t u = true) : u < 864 ∧ tag (other p) b y u := by
    simp only [liftOK, decide_eq_true_eq] at hu
    refine ⟨hu.1, ?_⟩
    unfold tag at *
    rw [hu.2]
    have he := (Nat.modEq_zero_iff_dvd.mpr hd).symm.add_right (other p * y) |>.trans hs
    rw [zero_add, mul_assoc] at he
    exact Nat.ModEq.cancel_left_of_coprime (by rcases hp with rfl | rfl <;> decide) he
  replace ht := (tag.inv hc).mp ht
  rw [add_mul, mul_assoc] at ht
  have key := (hc.symm.add_right (other p * (y*c))).trans ht
  refine ⟨y, ?_⟩
  simp only [tag.inv hc]
  rcases hp with rfl | rfl
  · simp only [splitOK, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨⟨h,h'⟩,e,d⟩ := hz
    rw [e] at key
    obtain ⟨g,i⟩ := aux h
    obtain ⟨g',i'⟩ := aux h'
    simp only [M,other,Nat.reduceSub, ↓reduceIte,Nat.ModEq] at key ⊢
    simp only [↓reduceIte] at h1
    by_cases h : y*c % 32 = U 3 z % 32
    · exact ⟨z,True.intro,g,h,i,h0⟩
    exact ⟨z+432,True.intro,g',by omega,i',h1⟩
  · norm_num [splitOK] at hz
    obtain ⟨⟨⟨h,h'⟩,h''⟩,e,d⟩ := hz
    rw [e] at key
    obtain ⟨g,i⟩ := aux h
    obtain ⟨g',i'⟩ := aux h'
    obtain ⟨g'',i''⟩ := aux h''
    norm_num [M,other,Nat.ModEq] at key ⊢
    norm_num at h1
    by_cases h : y*c % 81 = U 2 z % 81
    · exact ⟨z,g,h,i,h0⟩
    by_cases h' : y*c % 81 = U 2 (z+18) % 81
    · exact ⟨z+18,g',h',i',h1.1⟩
    exact ⟨z+36,g'',by omega,i'',h1.2⟩

lemma grid_step (p r : ℕ) : grid p (r+26) = p * grid p r := by
  have hd : (r+26) / 26 = r / 26 + 1 := by omega
  have hm : (r+26) % 26 = r % 26 := by omega
  unfold grid
  rw [hd, hm, pow_succ]
  ring

lemma den_pos {p} (hp : prime p) : 0 < den p := by
  rcases hp with rfl | rfl <;> decide

def top (p : ℕ) := if p = 3 then 312 else 416

set_option maxHeartbeats 0 in
lemma grid_bound {p r} (hp : prime p) (hr : r < top p) :
    grid p (r+1) ≤ den p * (if r < 182 then 1 else 2350) := by
  let f (p r : ℕ) := decide (grid p (r+1) ≤ den p * (if r < 182 then 1 else 2350))
  have h : allN (f p) (top p) = true := by
    rcases hp with rfl | rfl <;> unfold f <;> decide +kernel
  exact of_decide_eq_true (allN_spec h hr)

lemma At.large {p a x r t} (hp : prime p) (ha : At p a x r t) (hx : 20 ≤ x)
    (hr : r < 182 ∨ 2350 < x ∧ r < top p) : 1 < a := by
  have hl : r < top p := by
    rcases hr with h | h
    · exact lt_of_lt_of_le h (by rcases hp with rfl | rfl <;> decide)
    exact h.2
  have k := grid_bound hp hl
  have l := ha.interval.2
  by_contra! h
  have hh : den p * x < den p * (if r < 182 then 1 else 2350) := lt_of_lt_of_le l ((Nat.mul_le_mul_left _ h).trans (by rw [mul_one]; exact k))
  have := (Nat.mul_lt_mul_left (den_pos hp)).mp hh
  split at this <;> omega

lemma shift {p a b x r s t u} (_hp : prime p) (ha : At p a x r t)
    (hb : At (other p) b x s t) (hu : turn p t u = true) (h : 1 < a) :
    ∃ c, a = p*c ∧ u < 864 ∧ At p c x (r+26) u ∧ At (other p) b x s u := by
  simp only [turn,decide_eq_true_eq] at hu
  obtain ⟨c,rfl,hc⟩ := ha.power.split h
  refine ⟨c,rfl,hu.1,⟨hc,?_,?_⟩,hb.power,hb.interval,?_⟩
  · have hi := ha.interval
    unfold bin at *
    rw [grid_step, show r+26+1=r+1+26 by omega, grid_step]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hi
  · have ht := ha.residue
    unfold tag Nat.ModEq at *
    rw [hu.2.1, Nat.mul_mod_mod, mul_left_comm, ← mul_assoc]
    exact ht
  · unfold tag
    rw [hu.2.2]
    exact hb.residue

lemma cover {p a x r n} (hl : grid p r * a ≤ den p * x)
    (hh : den p * x < grid p (r+n+1) * a) :
    ∃ d ≤ n, bin p a x (r+d) := by
  induction n with
  | zero => exact ⟨0,le_rfl,hl,hh⟩
  | succ n ih =>
    by_cases h : den p * x < grid p (r+n+1) * a
    · obtain ⟨d,hd,hi⟩ := ih h
      exact ⟨d,by omega,hi⟩
    exact ⟨n+1,le_rfl,le_of_not_gt h,hh⟩

def goodArc (p r : ℕ) : Bool :=
  let q := other p
  let c := arc p r
  let d := den p
  let l := grid p r
  let h := grid p (r+1)
  c == 0 || (decide (
    d ≤ l ∧ h ≤ d * 49 ∧ M q * h ≤ 2350 * d ∧
    20 * q * l ≤ 2350 * (l - d) ∧
    grid p (lo c) * q + d ≤ l ∧ h ≤ grid p (lo c + len c + 1) * q + d ∧
    lo c + len c < lim p ∧ off c ≤ 182 ∧ wid c ≤ off c) &&
    allN (fun j =>
      let s := j+182
      decide (grid q (s-off c) * l ≤ grid q s * (l-d) ∧
        grid q (s+1) * (h-d) ≤ grid q (s-off c+wid c+1) * h)) (lim q - 182))

set_option maxHeartbeats 0 in
lemma checkedArc {p r} (hp : prime p) (hr : r < top p) (hl : 182 ≤ r) :
    goodArc p r = true := by
  have h : allN (fun i => goodArc p (i+182)) (top p - 182) = true := by
    rcases hp with rfl | rfl <;> decide +kernel
  simpa only [Nat.sub_add_cancel hl] using
    (allN_spec h (i := r-182) (by omega))

lemma ratio_bounds {a b x y q d e l h g f L H G F : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hx : 2350 < x) (eq : x = a + q*y)
    (h1 : l*a ≤ d*x) (h2 : d*x < h*a) (h3 : g*(q*b) ≤ e*x) (h4 : e*x < f*(q*b))
    (hl : d ≤ l) (hk : 20*q*l ≤ 2350*(l-d))
    (ha : L*q + d ≤ l) (hb : h ≤ H*q + d)
    (hc : G*l ≤ g*(l-d)) (hi : f*(h-d) ≤ F*h) :
    20 ≤ y ∧ L*a ≤ d*y ∧ d*y < H*a ∧ G*b ≤ e*y ∧ e*y < F*b := by
  have lp : 0 < l := by omega
  have hp : d < h := by
    have ax : a ≤ x := by omega
    by_contra! hle
    exact (not_le_of_gt h2) (Nat.mul_le_mul hle ax)
  have he : (l-d)*x ≤ l*q*y := by
    nlinarith only [congrArg (· * x) (Nat.sub_add_cancel hl), h1, congrArg (l * ·) eq]
  have hf : h*q*y < (h-d)*x := by
    nlinarith only [congrArg (· * x) (Nat.sub_add_cancel hp.le), h2, congrArg (h * ·) eq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ (show 0 < l*q by positivity)).mp
    nlinarith only [hk, Nat.mul_le_mul_right (l-d) hx.le, he]
  · apply (mul_le_mul_iff_right₀ hq).mp
    nlinarith only [Nat.mul_le_mul_right a ha, h1, congrArg (d * ·) eq]
  · apply (Nat.mul_lt_mul_left hq).mp
    nlinarith only [Nat.mul_le_mul_right a hb, h2, congrArg (d * ·) eq]
  · apply (mul_le_mul_iff_right₀ (show 0 < l*q by positivity)).mp
    nlinarith only [Nat.mul_le_mul_right (q*b) hc, Nat.mul_le_mul_right (l-d) h3,
      Nat.mul_le_mul_left e he]
  · apply (Nat.mul_lt_mul_left (show 0 < h*q by exact Nat.mul_pos (hd.trans hp) hq)).mp
    nlinarith only [Nat.mul_le_mul_right (q*b) hi,
      Nat.mul_lt_mul_of_pos_right h4 (Nat.sub_pos_of_lt hp), Nat.mul_le_mul_left e hf.le]

lemma act_spec {p a b x r s t} (hp : prime p) (hx : 2350 < x)
    (ha : At p a x r t) (hb : At (other p) b x s t) (ht : t < 864)
    (hr : 182 ≤ r) (hr' : r < top p) (hs : 182 ≤ s) (hs' : s < lim (other p))
    (hm : (act p r s).testBit t = true)
    (ih : ∀ a b y i j u, 20 ≤ y → y < x → i < lim p → j < lim (other p) → u < 864 →
      At p a y i u → At (other p) b y j u → (swap p raw i j).testBit u = true → Dir p a b y) :
    Dir p a b x := by
  have h := checkedArc hp hr' hr
  unfold act actUsing at hm
  dsimp only at hm
  split at hm
  · simp at hm
  next hn =>
    simp only [goodArc, Bool.or_eq_true, beq_iff_eq, hn, false_or, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hl,hh,hq,hk,hl',hh',hlm,hoff,hw⟩,hj⟩ := h
    have h' := allN_spec hj (i := s-182) (by omega)
    simp only [Nat.sub_add_cancel hs, decide_eq_true_eq] at h'
    have hpos := den_pos hp
    have hd : M (other p) ∣ a := by
      apply ha.power.dvd hp
      right
      by_contra! hlt
      have hh1 := Nat.mul_le_mul_right (M (other p)) ha.interval.2.le
      have hh2 := Nat.mul_le_mul_right a hq
      have hlt' := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_le_of_lt hx.le hlt (by omega)) hpos
      nlinarith only [hh1,hh2,hlt']
    have hv : a ≤ x := (mul_le_mul_iff_right₀ hpos).mp
      ((Nat.mul_le_mul_right a hl).trans ha.interval.1)
    have hu : 1 < b := hb.large (other_prime hp) (by omega)
      (.inr ⟨hx,lt_trans hs' (by rcases hp with rfl | rfl <;> decide)⟩)
    obtain ⟨b,rfl,hb0⟩ := hb.power.split hu
    obtain ⟨z,hz,h0,h1⟩ := cut_spec hp ht hm
    obtain ⟨y,u,eq,hu',hy,hb',hit⟩ := lift_tags hp ha.power hd ha.residue hb.residue hz h0 h1 hv
    have qp : 0 < other p := by rcases hp with rfl | rfl <;> decide
    obtain ⟨h20,l,h,g,f⟩ := ratio_bounds hpos qp hx eq ha.interval.1 ha.interval.2
      hb.interval.1 hb.interval.2 hl hk hl' hh' h'.1 h'.2
    obtain ⟨i,hi,hi'⟩ := cover l h
    obtain ⟨j,hj,hj'⟩ := cover g f
    have hyx : y < x := by have := ha.power.pos hp; nlinarith only [eq, this, qp]
    have hm' := meet_spec (meet_spec hit hi) hj
    rw [eq]
    exact addStrip hp (ih _ _ _ _ _ _ h20 hyx (by omega) (by omega) hu'
      ⟨ha.power,hi',hy⟩ ⟨hb0,hj',hb'⟩ hm')

def Wide (p x : ℕ) := ∀ a b i j u, i < lim p → j < lim (other p) → u < 864 →
  At p a x i u → At (other p) b x j u → (swap p raw i j).testBit u = true → Dir p a b x

def Safe (x : ℕ) := ∀ a b r s t, 182 ≤ r → r < 234 → 182 ≤ s → s < 286 → t < 864 →
  At 3 a x r t → At 2 b x s t → (masks r s).testBit t = true → E a b (x+1)

lemma extend_spec {p a b x r s t n f} (hp : prime p) (hx : 20 ≤ x)
    (ha : At p a x r t) (hb : At (other p) b x s t) (ht : t < 864)
    (hr : 182 ≤ r + n*26) (hl : r < lim p)
    (hm : (extend p f n r).testBit t = true)
    (ih : ∀ a i u, 182 ≤ i → i < lim p → u < 864 → At p a x i u →
      At (other p) b x s u → (f i).testBit u = true → Dir p a b x) : Dir p a b x := by
  induction n generalizing a r t with
  | zero => exact ih _ _ _ (by omega) hl ht ha hb hm
  | succ n ind =>
    rw [extend] at hm
    split at hm
    next h =>
      obtain ⟨u,hu,hm'⟩ := rot_spec hp ht hm
      obtain ⟨c,rfl,hu',hc,hb'⟩ := shift hp ha hb hu (ha.large hp hx (.inl h))
      exact grow hp (ind hc hb' hu' (by omega) (by unfold lim; split <;> omega) hm')
    next h => exact ih _ _ _ (by omega) hl ht ha hb hm

lemma widen {x} (hx : 20 ≤ x) (hi : Safe x) : Wide 3 x := by
  intro a b r s t hr hs ht ha hb hm
  change (extend 3 (fun i => extend 2 (masks i) 7 s) 7 r).testBit t = true at hm
  refine extend_spec (p := 3) (by decide) hx ha hb ht (by omega) hr hm ?_
  intro c i u hl hr hu hc hb' hm'
  refine extend_spec (p := 2) (by decide) hx hb' hc hu (by omega) hs hm' ?_
  intro d j v hk hs hv hd hc' hm''
  exact hi _ _ _ _ _ hl hr hk hs hv hc' hd hm''

lemma play_spec {p a b x r s t n} (hp : prime p) (hx : 2350 < x)
    (ha : At p a x r t) (hb : At (other p) b x s t) (ht : t < 864)
    (hr : 182 ≤ r) (hr' : r + n*26 < top p) (hs : 182 ≤ s) (hs' : s < lim (other p))
    (hm : (play p s n r).testBit t = true)
    (ih : ∀ y, 20 ≤ y → y < x → Wide p y) : Dir p a b x := by
  have H := fun a b y i j u h1 h2 => ih y h1 h2 a b i j u
  induction n generalizing a r t with
  | zero => exact act_spec hp hx ha hb ht hr (by omega) hs hs' hm H
  | succ n ind =>
    rw [play, playUsing, Nat.testBit_or, Bool.or_eq_true] at hm
    rcases hm with hm | hm
    · exact act_spec hp hx ha hb ht hr (by omega) hs hs' hm H
    obtain ⟨u,hu,hm'⟩ := rot_spec hp ht hm
    obtain ⟨c,rfl,hu',hc,hb'⟩ := shift hp ha hb hu
      (ha.large hp (by omega) (.inr ⟨hx,by omega⟩))
    exact grow hp (ind hc hb' hu' (by omega) (by omega) hm')

lemma descent {x} (hx : 2350 < x) (ih : ∀ y, 20 ≤ y → y < x → Safe y)
    (cl : ∀ r, r < 52 → checkRow r = true) : Safe x := by
  intro a b r s t hr hr' hs hs' ht ha hb hm
  have h := allN_spec (cl (r-182) (by omega)) (i := s-182) (by omega)
  simp only [Nat.sub_add_cancel hr,Nat.sub_add_cancel hs,passes,supported,beq_iff_eq] at h
  have h' := congrArg (fun w : ℕ => w.testBit t) h
  simp only [Nat.testBit_and, Nat.testBit_or, hm, Bool.true_and, Bool.or_eq_true] at h'
  have H y h1 h2 := widen h1 (ih y h1 h2)
  rcases h' with h' | h'
  · exact play_spec (p := 3) (by decide) hx ha hb ht hr
      (by change r + 3*26 < 312; omega) hs hs' h' H
  · refine play_spec (p := 2) (by decide) hx hb ha ht hs
      (by change s + 5*26 < 416; omega) hr hr' h' ?_
    intro y h1 h2 a b i j v hi hj hv ha hb hw
    exact H y h1 h2 b a j i v hj hi hv hb ha hw

lemma emptyE (i j : ℕ) : E (3^i) (2^(j+1)) 0 := by
  induction i with
  | zero =>
    induction j with
    | zero => exact E.start
    | succ j ih => rw [pow_succ' 2 (j+1)]; exact E.right ih
  | succ i ih => rw [pow_succ' 3]; exact E.up ih

lemma search_ok {i j z n} (h : search i j z n = true) : E (3^i) (2^(j+1)) z := by
  induction n generalizing i j z with
  | zero =>
    simp [search] at h
    exact h.symm ▸ emptyE i j
  | succ n ih =>
    simp only [search, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne,
      decide_eq_true_eq] at h
    rcases h with rfl | ⟨⟨hi,hj⟩,h⟩
    · exact emptyE i j
    rcases h with ⟨⟨h1,h2⟩,h3⟩ | h3
    · have h4 := E.col (ih h3)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j), ← pow_succ' 2] at h4
      convert h4 using 1
      omega
    · have h4 := E.up (ih h3)
      rwa [← pow_succ' 3, Nat.sub_add_cancel (by omega : 1 ≤ i)] at h4

set_option maxHeartbeats 0 in
lemma grid_mono {p r s} (hp : prime p) (h : r ≤ s) (hs : s ≤ 310) :
    grid p r ≤ grid p s := by
  have hm : allN (fun i => decide (grid p i ≤ grid p (i+1))) 310 = true := by
    rcases hp with rfl | rfl <;> decide +kernel
  induction s with
  | zero => obtain rfl : r = 0 := by omega
            exact le_rfl
  | succ s ih =>
    obtain rfl | h' := Nat.eq_or_lt_of_le h
    · exact le_rfl
    exact (ih (by omega) (by omega)).trans (of_decide_eq_true (allN_spec hm (i := s) (by omega)))

lemma seek_ok {p a x r l n} (hp : prime p) (hi : bin p a x r)
    (hl : l ≤ r) (hr : r < l + 2^n) (ht : l + 2^n ≤ 310) :
    seek p a x n l = r := by
  induction n generalizing l with
  | zero =>
    rw [seek]
    norm_num at hr
    omega
  | succ n ih =>
    rw [seek]
    rw [pow_succ] at hr ht
    split
    next h =>
      have h' : l + 2^n ≤ r := by
        by_contra! h'
        exact hi.2.not_ge ((Nat.mul_le_mul_right a
          (grid_mono hp (show r+1 ≤ l+2^n by omega) (by omega))).trans h)
      exact ih h' (by omega) (by omega)
    next h =>
      have h' : r < l + 2^n := by
        by_contra! h'
        exact h ((Nat.mul_le_mul_right a (grid_mono hp h' (by omega))).trans hi.1)
      exact ih hl h' (by omega)

lemma bin_bounds {p a x r} (hp : prime p) (hi : bin p a x r)
    (hl : 182 ≤ r) (hr : r < lim p) :
    a ≤ x ∧ x < (if p = 3 then 9 else 16) * a := by
  have he : lim p ≤ 310 := by unfold lim; split <;> decide
  have h := (Nat.mul_le_mul_right a (grid_mono hp hl (by omega))).trans hi.1
  have k := hi.2.trans_le (Nat.mul_le_mul_right a (grid_mono hp hr he))
  have b : grid p (lim p) = den p * (if p = 3 then 9 else 16) := by
    rcases hp with rfl | rfl <;> decide
  rw [b, mul_assoc] at k
  exact ⟨(mul_le_mul_iff_right₀ (den_pos hp)).mp h, (Nat.mul_lt_mul_left (den_pos hp)).mp k⟩

set_option maxHeartbeats 0 in
lemma code_ok {t x i j} (ht : t < 864) (ha : tag 3 (3^i) x t) (hb : tag 2 (2^j) x t) :
    code 3 (x*11^i) = t/54 ∧ code 2 (x*41^j) = t%54 := by
  have h : allN (fun u => decide (code 3 (U 3 u) = u/54 ∧ code 2 (U 2 u) = u%54))
      864 = true := by decide +kernel
  have a := (tag.inv (c := 11^i) (by
    rw [← mul_pow]; simpa using (show 3*11 ≡ 1 [MOD M 3] by decide).pow i)).mp ha
  have b := (tag.inv (c := 41^j) (by
    rw [← mul_pow]; simpa using (show 2*41 ≡ 1 [MOD M 2] by decide).pow j)).mp hb
  change _ % 32 = _ % 32 at a
  change _ % 81 = _ % 81 at b
  have hh := of_decide_eq_true (allN_spec h ht)
  simpa only [code, ↓reduceIte, show (2:ℕ) ≠ 3 by decide, a, b] using hh

lemma small_safe {x} (hx : 20 ≤ x) (hx' : x ≤ 2350)
    (ck : ∀ i j, i < 8 → j < 11 → small i j = true) : Safe x := by
  intro a b r s t hr hr' hs hs' ht ha hb hm
  obtain ⟨i,rfl⟩ := ha.power
  obtain ⟨j,rfl⟩ := hb.power
  obtain ⟨a1,a2⟩ := bin_bounds (by decide : prime 3) ha.interval hr hr'
  obtain ⟨b1,b2⟩ := bin_bounds (by decide : prime 2) hb.interval hs hs'
  norm_num at a2 b2
  cases j with
  | zero => norm_num at b2; omega
  | succ j =>
    have hi : i < 8 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 3) h
      norm_num at this
      omega
    have hj : j < 11 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ j+1 by omega)
      norm_num at this
      omega
    have hl : low i j ≤ x := by unfold low; omega
    have hh : x < high i j := by unfold high; omega
    have h := allN_spec (ck i j hi hj) (i := x-low i j) (by omega)
    rw [Nat.add_sub_of_le hl] at h
    obtain ⟨u,v⟩ := code_ok ht ha.residue hb.residue
    have a := seek_ok (by decide : prime 3) ha.interval hr
      (n := 7) (by omega) (by decide)
    have b := seek_ok (by decide : prime 2) hb.interval hs
      (n := 7) (by omega) (by decide)
    simp only [testOne,u,v,Nat.div_add_mod,a,b,hm,Bool.not_true,Bool.or_false,
      Bool.or_eq_true,decide_eq_true_eq] at h
    exact search_ok (h.resolve_left (by omega))

theorem staircase {x r s t a b} (hx : 20 ≤ x) (hr : 182 ≤ r) (hr' : r < 234)
    (hs : 182 ≤ s) (hs' : s < 286) (ht : t < 864) (ha : At 3 a x r t) (hb : At 2 b x s t)
    (hm : (masks r s).testBit t = true)
    (cl : ∀ r, r < 52 → checkRow r = true) (ck : ∀ i j, i < 8 → j < 11 → small i j = true) :
    E a b (x+1) := by
  suffices H : ∀ y, 20 ≤ y → Safe y from H x hx _ _ _ _ _ hr hr' hs hs' ht ha hb hm
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hy
    by_cases h : y ≤ 2350
    · exact small_safe hy h ck
    exact descent (by omega) (fun z hz hzy => ih z hzy hz) cl

/- Reading a staircase as a path. Negative inputs to the very same relation
   correspond to the operations x ↦ 3*x+1 and exact halving. -/
def Jump (a b : ℤ) := a = 2*b ∨ b = 3*a-1
abbrev Walk := Relation.ReflTransGen Jump

lemma E.shape {p q z} (h : E p q z) :
    (p : ℤ) % 2 = 1 ∧ (q : ℤ) % 2 = 0 ∧ (q : ℤ) % 3 ≠ 0 ∧ (z : ℤ) % 2 = 0 ∧
    0 < p ∧ 2 ≤ q := by
  induction h <;> try norm_num
  all_goals try rw [Nat.cast_sub (by omega)]
  all_goals (push_cast; omega)

lemma E.path {p q z} (h : E p q z) {a b : ℤ}
    (e : (p : ℤ)*(2*a-1)+1 = (q : ℤ)*b+z) : Walk a b := by
  induction h generalizing a b with
  | start =>
    norm_num at e
    obtain rfl : a = b := by omega
    exact .refl
  | up h ih =>
    push_cast at e
    apply Relation.ReflTransGen.head (show Jump a (3*a-1) from Or.inr rfl)
    apply ih
    linear_combination e
  | right h ih =>
    push_cast at e
    refine Relation.ReflTransGen.tail (ih (b := 2*b) ?_) (Or.inl rfl)
    linear_combination e
  | @col p q z h ih =>
    obtain ⟨hp,hq,_,hz,hp',_⟩ := h.shape
    rw [Nat.cast_sub (by omega)] at e
    push_cast at e
    have hh : (p : ℤ)*(a-1)+1 = (q : ℤ)*b+z := by linarith only [e]
    have k := congrArg (· % 2) hh
    rw [Int.add_emod, Int.add_emod (_ * b), Int.mul_emod, Int.mul_emod (_ : ℤ) b, hp,hq,hz] at k
    norm_num at k
    have h2 : a = 2*(a/2) := by omega
    refine Relation.ReflTransGen.head (Or.inl h2) (ih ?_)
    rw [← h2]
    exact hh
  | @row p q z h ih =>
    obtain ⟨_,_,hq,_,_,hq'⟩ := h.shape
    rw [Nat.cast_sub (by omega)] at e
    push_cast at e
    have hh : (q : ℤ)*(b+1) = 3*((p : ℤ)*(2*a-1)+1-z) := by linear_combination -e
    have h3 : (3:ℤ) ∣ b+1 :=
      (Int.prime_three.dvd_mul.mp (show (3:ℤ) ∣ (q : ℤ)*(b+1) from ⟨_,hh⟩)).resolve_left
        (fun h => hq (Int.emod_eq_zero_of_dvd h))
    obtain ⟨c,hc⟩ := h3
    refine Relation.ReflTransGen.tail (ih (b := c) ?_) (Or.inr (by omega))
    rw [hc] at hh
    linarith only [hh]

lemma lead (a : ℤ) (i : ℕ) :
    ∃ c, Walk a c ∧ 2*c-1 = (3:ℤ)^i*(2*a-1) := by
  induction i with
  | zero => exact ⟨a,.refl,by ring⟩
  | succ i ih =>
    obtain ⟨c,h,e⟩ := ih
    exact ⟨_, h.tail (show Jump c (3*c-1) from Or.inr rfl), by rw [pow_succ']; linear_combination 3*e⟩

lemma trail (b : ℤ) (i : ℕ) : Walk ((2:ℤ)^i*b) b := by
  induction i with
  | zero => simp only [pow_zero,one_mul]; exact .refl
  | succ i ih => rw [pow_succ', mul_assoc]; exact .head (Or.inl rfl) ih

open Real

lemma log_irr : Irrational (log ((3:ℝ)^8) / log ((2:ℝ)^54)) := by
  have ha : 0 < log ((3:ℝ)^8) := log_pos (by norm_num)
  have hb : 0 < log ((2:ℝ)^54) := log_pos (by norm_num)
  rintro ⟨q,hq⟩
  rw [Rat.cast_def] at hq
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have e := (div_eq_div_iff hd.ne' hb.ne').mp hq
  have hnum : 0 < (q.num : ℝ) := pos_of_mul_pos_left (e.symm ▸ mul_pos ha hd) hb.le
  have hq' : 0 < q.num := by exact_mod_cast hnum
  have hnp : 0 < q.num.toNat := by omega
  have hn : (q.num.toNat : ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hq'.le
  have he : ((2:ℝ)^54)^q.num.toNat = ((3:ℝ)^8)^q.den := by
    apply Real.log_injOn_pos (by simp)
      (by simp)
    rw [log_pow, log_pow _ q.den, hn]
    linarith only [e]
  have en : ((2:ℕ)^54)^q.num.toNat = ((3:ℕ)^8)^q.den := by exact_mod_cast he
  have l : 2 ∣ ((2:ℕ)^54)^q.num.toNat :=
    dvd_pow (dvd_pow_self _ (by decide : 54 ≠ 0)) hnp.ne'
  rw [en] at l
  exact (by decide : ¬ 2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow
    (Nat.prime_two.dvd_of_dvd_pow l))

lemma multiples {a b l u : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : l < u)
    (hi : Irrational (a / b)) :
    ∃ i j : ℕ, l < i*a - j*b ∧ (i:ℝ)*a - j*b < u := by
  obtain ⟨d,hd,h0,h1⟩ := (dense_addSubgroupClosure_pair_iff.mpr hi).exists_between
    (show 0 < min (u-l) (min a b) by positivity)
  obtain ⟨m,n,rfl⟩ := AddSubgroup.mem_closure_pair.mp hd
  simp only [zsmul_eq_mul] at h0 h1
  obtain ⟨hd,h1⟩ := lt_min_iff.mp h1
  obtain ⟨h2,h3⟩ := lt_min_iff.mp h1
  have aux (a b l u : ℝ) (m n : ℕ) (hb : 0 < b)
      (he : 0 < m*a - n*b) (hh : m*a - n*b < u-l) :
      ∃ i j : ℕ, l < i*a - j*b ∧ (i:ℝ)*a - j*b < u := by
    obtain ⟨j,hj⟩ := exists_nat_gt (-l/b)
    have h := (div_lt_iff₀ hb).mp hj
    let d := m*a - n*b
    let k := ⌊(l+j*b)/d⌋₊
    have hk : (k : ℝ)*d ≤ l+j*b := (le_div_iff₀ he).mp
      (Nat.floor_le (by exact div_nonneg (by linarith) he.le))
    have ht : l+j*b < ((k:ℝ)+1)*d := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
    refine ⟨(k+1)*m,j+(k+1)*n,?_⟩
    push_cast
    dsimp [d] at hk ht
    constructor <;> linarith only [hk,ht,hh]
  by_cases hm : 0 ≤ m
  · have hn : n ≤ 0 := by
      by_contra! h
      have hh : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
      have hm' : (0:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have e : (m.toNat:ℝ) * a - ((-n).toNat:ℝ)*b = m*a + n*b := by
      rw [show (m.toNat:ℝ) = m by exact_mod_cast Int.toNat_of_nonneg hm,
        show ((-n).toNat:ℝ) = -n by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -n)]
      ring
    exact aux _ _ _ _ _ _ hb (by rw [e]; exact h0) (by rw [e]; exact hd)
  · have hn : 0 ≤ n := by
      by_contra! h
      have hn' : (n:ℝ) < 0 := by exact_mod_cast h
      have hm' : (m:ℝ) < 0 := by exact_mod_cast (show m < 0 by omega)
      nlinarith
    have e : (n.toNat:ℝ) * b - ((-m).toNat:ℝ)*a = m*a + n*b := by
      rw [show (n.toNat:ℝ) = n by exact_mod_cast Int.toNat_of_nonneg hn,
        show ((-m).toNat:ℝ) = -m by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -m)]
      ring
    obtain ⟨j,i,h,h'⟩ := aux b a (-u) (-l) n.toNat (-m).toNat ha
      (by rw [e]; exact h0) (by rw [e]; linarith)
    exact ⟨i,j,by constructor <;> linarith⟩

lemma ratios (h t : ℕ) {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    ∃ i j : ℕ, (3:ℝ)^(h+8*i) / 2^(t+54*j) ∈ Set.Ioo l u := by
  let c := log ((3:ℝ)^h / 2^t)
  obtain ⟨i,j,h1,h2⟩ := multiples (l := log l - c) (u := log u - c)
    (log_pos (by norm_num)) (log_pos (by norm_num))
    (sub_lt_sub_right (Real.log_lt_log hl hu) _) log_irr
  refine ⟨i,j,?_⟩
  have he : log ((3:ℝ)^(h+8*i) / 2^(t+54*j)) =
      c + (i*log ((3:ℝ)^8) - j*log ((2:ℝ)^54)) := by
    unfold c
    rw [pow_add, pow_add, pow_mul, pow_mul 2, log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_pow _ i, log_pow _ j]
    ring
  exact ⟨(log_lt_log_iff hl (by positivity)).mp (by rw [he]; exact sub_lt_iff_lt_add'.mp h1),
    (log_lt_log_iff (by positivity) (hl.trans hu)).mp (by rw [he]; exact lt_sub_iff_add_lt'.mp h2)⟩

lemma balance (a b : ℝ) (ha : 1 ≤ |a|) (hab : 0 < b/a) (h t : ℕ) :
    ∃ i j : ℕ, (2^(t+54*j)*b + 101/100) / (3^(h+8+8*i)*a) ∈
      Set.Ioo (995/1000 : ℝ) (1005/1000) := by
  obtain ⟨i,j,h1,h2⟩ := ratios (h+8) t (l := 999/1000*(b/a)) (u := 1001/1000*(b/a))
    (by positivity) (by linarith)
  refine ⟨i,j,?_⟩
  let P := (3:ℝ)^(h+8+8*i)
  let Q := (2:ℝ)^(t+54*j)
  have hp : 6561 ≤ P := by
    exact (show (3:ℝ)^8 ≤ P from pow_le_pow_right₀ (by norm_num) (by omega))
        |>.trans' (by norm_num)
  have hq : 0 < Q := by unfold Q; positivity
  have hr : 0 < P/Q := div_pos (by linarith) hq
  have he : Q*b / (P*a) = (b/a)/(P/Q) := by simp [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]
  have hx : 998/1000 < Q*b / (P*a) ∧ Q*b / (P*a) < 1002/1000 := by
    rw [he, lt_div_iff₀ hr, div_lt_iff₀ hr]
    change 999/1000*(b/a) < P/Q at h1
    change P/Q < 1001/1000*(b/a) at h2
    constructor <;> linarith only [h1,h2,hab]
  have hw : |(101/100)/(P*a)| < 1/1000 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<101/100),abs_mul,abs_of_pos (by linarith : 0<P)]
    rw [div_lt_iff₀ (by nlinarith : 0 < P * |a|)]
    nlinarith
  change (Q*b+101/100)/(P*a) ∈ _
  rw [add_div]
  obtain ⟨hl,hu⟩ := abs_lt.mp hw
  constructor <;> linarith

lemma choose_box (a b : ℝ) (ha : a ≠ 0)
    (hb : (b+101/100)/a ∈ Set.Ioo (995/1000 : ℝ) (1005/1000)) :
    ∃ i j : ℕ, let P := (3:ℝ)^(4+8*i)
               let Q := (2:ℝ)^(5+54*j)
               P < P*a-Q*b ∧ P*a-Q*b < 102/100*P ∧
               Q < P*a-Q*b ∧ P*a-Q*b < 102/100*Q := by
  let c := (b+101/100)/a
  let S := {r : ℝ | 0 < r ∧ r < r*a-b ∧ r*a-b < 102/100*r ∧ 1 < r*a-b ∧ r*a-b < 102/100}
  have hs : IsOpen S := by
    have h : Continuous (fun r : ℝ => r*a-b) := by fun_prop
    have h' : Continuous (fun r : ℝ => 102/100*r) := by fun_prop
    exact (isOpen_lt (continuous_const (y := 0)) continuous_id).inter
      ((isOpen_lt continuous_id h).inter ((isOpen_lt h h').inter
        ((isOpen_lt (continuous_const (y := 1)) h).inter
          (isOpen_lt h (continuous_const (y := 102/100))))))
  have hc : c ∈ S := by
    have e : c*a = b+101/100 := div_mul_cancel₀ _ ha
    obtain ⟨h1,h2⟩ := hb
    change 995/1000 < c at h1
    change c < 1005/1000 at h2
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨l,u,⟨hl,hu⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds hc)
  obtain ⟨i,j,hij⟩ := ratios 4 5 hc.1 hu
  obtain ⟨_,h1,h2,h3,h4⟩ := h (show _ ∈ Set.Ioo l u from ⟨hl.trans hij.1,hij.2⟩)
  refine ⟨i,j,?_⟩
  have hq : 0 < (2:ℝ)^(5+54*j) := by positivity
  field_simp at h1 h2 h3 h4
  dsimp only
  constructor
  · linarith
  refine ⟨?_,?_,?_⟩ <;> linarith

lemma enter {a b : ℤ} (ha : (2*a-1) % 32 = 1) (hb : b % 81 = 80)
    {i j : ℕ} (hi : 4 ≤ i) (hj : 5 ≤ j)
    (hx : let P := (3:ℝ)^i
          let Q := (2:ℝ)^j
          let X := P*(2*a-1)-Q*b
          P < X ∧ X < 102/100*P ∧ Q < X ∧ X < 102/100*Q)
    (cl : ∀ r, r < 52 → checkRow r = true) (ck : ∀ i j, i < 8 → j < 11 → small i j = true)
    (init : (masks 182 182).testBit 0 = true) : Walk a b := by
  let z := (3:ℤ)^i*(2*a-1)-2^j*b
  let x := z.toNat
  have hp : (81:ℤ) ≤ 3^i := by
    exact (show (3:ℤ)^4 ≤ 3^i from pow_le_pow_right₀ (by decide) hi)
  have he : (z : ℝ) = (3:ℝ)^i*(2*a-1)-2^j*b := by unfold z; push_cast; rfl
  dsimp only at hx
  rw [← he] at hx
  obtain ⟨hl,hu,hl',hu'⟩ := hx
  have hz : (3:ℤ)^i < z := by exact_mod_cast hl
  have hzx : (x:ℤ) = z := Int.toNat_of_nonneg (by omega)
  have e : (x : ℝ) = z := by exact_mod_cast hzx
  rw [← e] at hl hu hl' hu'
  have aux {p n : ℕ} (h : prime p)
      (hl : (p:ℝ)^n < (x:ℝ)) (hu : (x:ℝ) < 102/100*(p:ℝ)^n) : bin p (p^n) x 182 := by
    have h1 : p^n < x := by exact_mod_cast hl
    have h2 : 100*x < 102*p^n := by
      have : (100:ℝ)*x < 102*(p:ℝ)^n := by linarith
      exact_mod_cast this
    have h3 : 102 * den p ≤ 100 * grid p 183 := by rcases h with rfl | rfl <;> decide
    refine ⟨Nat.mul_le_mul_left _ h1.le,?_⟩
    have h4 := Nat.mul_lt_mul_of_pos_left h2 (den_pos h)
    nlinarith only [h4,Nat.mul_le_mul_right (p^n) h3]
  have dp : (81:ℤ) ∣ 3^i := pow_dvd_pow 3 hi
  have dq : (32:ℤ) ∣ 2^j := pow_dvd_pow 2 hj
  have hp' : tag 3 (3^i) x 0 := by
    change x ≡ 3^i * 1 [MOD 32]
    rw [mul_one, Nat.ModEq, ← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod, hzx]
    unfold z
    push_cast
    rw [Int.sub_emod, Int.mul_emod, ha, Int.mul_emod _ b, Int.emod_eq_zero_of_dvd dq]
    simp
  have hq' : tag 2 (2^j) x 0 := by
    change x ≡ 2^j * 1 [MOD 81]
    rw [mul_one, Nat.ModEq, ← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod, hzx]
    unfold z
    push_cast
    rw [Int.sub_emod, Int.mul_emod, Int.emod_eq_zero_of_dvd dp, Int.mul_emod _ b, hb]
    omega
  have hE := staircase (a := 3^i) (b := 2^j) (x := x) (t := 0) (r := 182) (s := 182)
    (by omega) le_rfl (by decide) le_rfl (by decide) (by decide)
    ⟨⟨i,rfl⟩,aux (by decide : prime 3) hl hu,hp'⟩
    ⟨⟨j,rfl⟩,aux (by decide : prime 2) hl' hu',hq'⟩ init cl ck
  apply hE.path
  push_cast
  rw [hzx]
  unfold z
  ring

lemma normalize (a : ℤ) : ∃ c, Walk a c ∧ (2*c-1)%32 = 1 := by
  have H : ∀ u : Fin 64, u.val % 2 = 1 → ∃ d : Fin 16,
      (3^d.val * u.val) % 64 = 1 ∨ (3^d.val * u.val) % 64 = 7 := by decide +kernel
  let u : Fin 64 := ⟨((2*a-1)%64).toNat, by omega⟩
  have hu : (u.val : ℤ) = (2*a-1)%64 := by dsimp [u]; omega
  obtain ⟨d,hd⟩ := H u (by omega)
  obtain ⟨c,hc,e⟩ := lead a d.val
  have hg : (2*c-1)%64 = 1 ∨ (2*c-1)%64 = 7 := by
    rw [e, Int.mul_emod, ← hu, show (u.val:ℤ) = (u.val:ℤ)%64 by omega, ← Int.mul_emod]
    exact_mod_cast hd
  rcases hg with h | h
  · exact ⟨c,hc,by omega⟩
  obtain ⟨k,hk,ek⟩ := lead (c/2) 7
  refine ⟨k,hc.trans (.head (Or.inl (by omega)) hk),?_⟩
  rw [ek]
  norm_num
  omega

set_option maxHeartbeats 0 in
lemma residueB (b : ℤ) (hb : b % 3 ≠ 0) : ∃ t : ℕ, (2^t*b)%81 = 80 := by
  have H : ∀ u : Fin 81, u.val % 3 ≠ 0 → ∃ t : Fin 54,
      (2^t.val * u.val) % 81 = 80 := by decide +kernel
  let u : Fin 81 := ⟨(b%81).toNat,by omega⟩
  have hu : (u.val : ℤ) = b%81 := by dsimp [u]; omega
  obtain ⟨t,ht⟩ := H u (by omega)
  refine ⟨t.val,?_⟩
  rw [Int.mul_emod, ← hu, show (u.val:ℤ) = (u.val:ℤ)%81 by omega, ← Int.mul_emod]
  exact_mod_cast ht

lemma sign {a c : ℤ} (h : Walk a c) : (0 < a → 0 < c) ∧ (a < 0 → c < 0) := by
  induction h with
  | refl => exact ⟨id,id⟩
  | tail _ hs ih => unfold Jump at hs; omega

lemma join {a b : ℤ} (hab : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) (hb : b%3 ≠ 0)
    (cl : ∀ r, r < 52 → checkRow r = true) (ck : ∀ i j, i < 8 → j < 11 → small i j = true)
    (ini : (masks 182 182).testBit 0 = true) : Walk a b := by
  obtain ⟨a',h',ha⟩ := normalize a
  obtain ⟨t,ht⟩ := residueB b hb
  have hs := sign h'
  have hu : 1 ≤ |(2:ℝ)*a'-1| := by
    have hh : (1:ℤ) ≤ |2*a'-1| := by rw [le_abs]; omega
    exact_mod_cast hh
  have hv : 0 < (b:ℝ) / (2*a'-1) := by
    rcases hab with ⟨h,k⟩ | ⟨h,k⟩
    · exact div_pos (by exact_mod_cast k)
        (by exact_mod_cast (show (0:ℤ) < 2*a'-1 by omega))
    · exact div_pos_of_neg_of_neg (by exact_mod_cast k)
        (by exact_mod_cast (show (2:ℤ)*a'-1 < 0 by omega))
  obtain ⟨m,n,hm⟩ := balance _ _ hu hv 0 t
  obtain ⟨c,hc,ec⟩ := lead a' (0+8+8*m)
  let d : ℤ := 2^(t+54*n)*b
  have hca : (2*c-1)%32 = 1 := by
    rw [ec,pow_add,pow_mul, Int.mul_emod,ha]
    have h3 : ((3:ℤ)^8) ≡ 1 [ZMOD 32] := by decide
    have h := h3.mul (h3.pow m)
    simp only [one_pow,one_mul,Int.ModEq] at h
    simpa using h
  have hdb : d%81 = 80 := by
    have h2 : (2:ℤ)^54 ≡ 1 [ZMOD 81] := by decide
    have h := ((h2.pow n).mul_left ((2:ℤ)^t)).mul_right b
    simpa only [d,pow_add,pow_mul,one_pow,mul_one,Int.ModEq,ht] using h
  have hc' : (2:ℝ)*c-1 = 3^(0+8+8*m)*(2*a'-1) := by exact_mod_cast ec
  have hd' : (d:ℝ) = 2^(t+54*n)*b := by unfold d; push_cast; rfl
  rw [← hc',← hd'] at hm
  obtain ⟨i,j,hij⟩ := choose_box _ _
    (by exact_mod_cast (show (2:ℤ)*c-1 ≠ 0 by omega)) hm
  exact h'.trans (hc.trans ((enter hca hdb (by omega : 4 ≤ 4+8*i)
    (by omega : 5 ≤ 5+54*j) hij cl ck ini).trans (trail b _)))

/-- The verified staircase connects nonzero endpoints of the same sign
whenever the target is prime to three. -/
theorem walk_of_same_sign {a b : ℤ} (hab : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0))
    (hb : b % 3 ≠ 0) : Walk a b :=
  join hab hb (fun _ => closed) (fun _ _ => cases_ok) init

end Stair
