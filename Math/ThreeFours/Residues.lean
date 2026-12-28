import Math.Shared.FiniteChecks
import Math.ThreeFours.ResidueSieve

set_option autoImplicit false

/-! ## Residues for the additive cases -/

namespace ThreeFours.QDomain.Sieve

open Checks Depth
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
def ps := [32,7,11,13,31,41,61,19,43]
def atlas : Chart := ⟨ps,eval% edges ps,eval% Depth.targets ps,
    eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : atlas.Good := by decide +kernel
abbrev M := atlas.M
abbrev mag := atlas.mag

def inverses : List Nat := eval% (mag.filter (fun y => y.gcd M == 1)).map fun y =>
  Depth.frac ps 1 y

def bases := mag ++ inverses
def bits : ℕ × ℕ × ℕ := eval% Depth.separate 23743 21121 22501 (Depth.points atlas)
  (((mag.flatMap fun a => mag.flatMap fun b => [a+b, a+M-b, a*b]) ++
    ((List.range 62).map Nat.factorial) ++
    twoDigitResidues ps ++
    (bases.flatMap fun x => reps.map fun n => ((x : ZMod M)^n).val)).map (Depth.key M))

def tag (x : ℕ) : Bool :=
  bits.1.testBit (x%23743) ^^ bits.2.1.testBit (x%21121) ^^ bits.2.2.testBit (x%22501)

def smallMask (p : ℕ) : ℕ := numeratorMask M bases p

def smallTag (n : ℕ) : Bool :=
  (eval% smallMask 8137).testBit (n%8137) && (eval% smallMask 8191).testBit (n%8191) &&
  (eval% smallMask 8209).testBit (n%8209) && (eval% smallMask 8231).testBit (n%8231) &&
  (eval% smallMask 8233).testBit (n%8233)

abbrev R := ZMod M

def small (x : R) : Bool := smallTag (min x.val (-x).val)

def side (x : R) : Bool := rootFilter tag small x

@[simp] theorem side_neg (x : R) : side (-x) = side x :=
  rootFilter_neg tag smallTag x

set_option maxRecDepth 8192
set_option maxHeartbeats 60000000

theorem right : ∀ a ∈ mag, ∀ b ∈ mag,
    side ((a:R)+b) = false ∧ side ((a:R)-b) = false ∧ side ((a:R)*b) = false := by
  decide +kernel

theorem units : ∀ a ∈ mag, Nat.Coprime a M → ∃ d ∈ inverses, (a:R)*d = 1 := by
  decide +kernel

theorem fact_right : ∀ a : Fin 62, side ((a.val.factorial : ℕ):R) = false := by
  decide +kernel

def Pass (x : R) : Prop := side x = true
instance : DecidablePred Pass := fun x => by unfold Pass; infer_instance

theorem left : ∀ t ∈ atlas.ts, ∀ z ∈ atlas.mag,
    Fibre Pass ((t:R)+z) ∧ Fibre Pass ((t:R)-z) := by
  iterate 4 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

variable {x y : ℚ}
theorem unsigned (w : Atom x) : ∃ t ∈ mag, Rep |x| (t:R) := ok.1.digit w

theorem digit (w : Atom x) : ∃ t ∈ mag, Rep x (t:R) ∨ Rep x (- (t:R)) :=
  ok.1.signed w

def Mark (x : ℚ) (c : Bool) : Prop := Marked side x c

theorem Mark.conflict (h : Mark x true) (g : Mark x false) : False :=
  Marked.conflict h g

theorem Mark.of_abs {c : Bool} (h : Mark x c) (e : |y| = |x|) : Mark y c :=
  Marked.of_abs side_neg h e

theorem Mark.outer {L s : ℕ} {u : ℚ} (hl : 9 ≤ L) (w : Atom x)
    (g : Outer (Family.N L) (x+y)) (e : |u| = |y|^(2^s : ℕ)) : Mark u true := by
  obtain ⟨k,h⟩ := g
  let T : ℚ := (Family.N L : ℚ)^(2^k : ℕ)
  obtain ⟨z,wz,hz⟩ : ∃ z : ℚ, Atom z ∧ |y| = |T+z| := by
    change |x+y| = T at h
    rcases abs_choice (x+y) with f|f
    · exact ⟨-x,w.neg,by rw [← h,f]; ring_nf⟩
    · exact ⟨x,w,by rw [← h,f]; ring_nf; simp⟩
  obtain ⟨b,hb,hp⟩ := rectangle ok (test := Pass)
    (by intro a; unfold Pass; rw [side_neg]; exact id) left hl k s wz hz
  exact Mark.of_abs (x := y^(2^s:ℕ)) ⟨_,hb.pow _,hp⟩ (by rw [e,abs_pow])

private theorem period : ∀ a ∈ bases, a^(2520+5)%M = a^5%M := by decide +kernel

theorem reduce_index {a n : ℕ} (ha : a ∈ bases) (w : Writes 1 n) :
    ∃ k ∈ reps, (a : ZMod M)^n = (a : ZMod M)^k :=
  QDomain.Sieve.reduce_period (period a ha) w

set_option maxHeartbeats 8000000

private theorem table : ∀ a ∈ bases, ∀ n ∈ reps, side ((↑(a^n:ℕ)):R) = false := by
  decide +kernel

private theorem fractions : ∀ a ∈ bases, small ((a:R)^2) = true ∧ small ((a:R)^4) = true := by
  decide +kernel

theorem Mark.power {x v u : ℚ} (h : Mark u true) (wx : Atom x) (wv : Atom v)
    (hx : 0 < x) (eq : u^v.den = x^v.num) : False := by
  obtain ⟨r,hr,tr⟩ := h
  exact ok.1.exclude_power (evaluate := fun a n => (a:R)^n) (label := side) (bit := false)
    units reduce_index (cast_power_table table) fractions
    hr (by simp [tr]) (rootFilter_pass tr).2 wx wv hx eq

end ThreeFours.QDomain.Sieve

/-! Any even positive subfactorial is a nonsquare. Divisibility by a
power of 59 forces an arbitrary subfactorial input to be at least that
large. These statements require no grammar condition on the input. -/
namespace ThreeFours.QDomain.Der
open Nat
local notation "D" => numDerangements
local instance qd59 : Fact (Nat.Prime 59) := ⟨by decide⟩

theorem nonsquare {m : ℕ} (hm : D m ≠ 0) (ev : 2 ∣ D m) : ¬IsSquare (D m) := by
  have odd : m%2 = 1 := by have := Cancel.derParity m; omega
  have lg : 3 ≤ m := by
    by_contra! h
    obtain rfl : m = 1 := by omega
    exact hm (by decide)
  have both : m ∣ D m + 1 ∧ m-2 ∣ D m + 1 := by
    rw [Cancel.der_odd odd]
    refine ⟨dvd_mul_right _ _,dvd_mul_of_dvd_right ?_ _⟩
    obtain ⟨i,rfl⟩ : ∃ i, m=i+3 := ⟨m-3,by omega⟩
    change i+1 ∣ D (i+2)
    rw [numDerangements_add_two]
    exact dvd_mul_right _ _
  obtain ⟨b,hb,d⟩ : ∃ b : ℕ, b%4=3 ∧ b ∣ D m + 1 := by
    by_cases h : m%4 = 3
    · exact ⟨m,h,both.1⟩
    exact ⟨m-2,by omega,both.2⟩
  have hj : jacobiSym (-1) b = -1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four hb]
  rintro ⟨n,e⟩
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
  rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at z
  exact ⟨(n:ZMod b),by push_cast; exact (eq_neg_of_add_eq_zero_left z).symm⟩

private theorem residue (m : ℕ) (h : 59 ∣ D m) : m%118=1 ∨ m%118=60 := by
  have f : ∀ a : Fin 118, 59 ∣ derMod 118 a.val → a.val=1 ∨ a.val=60 := by
    decide +kernel
  apply f ⟨m%118,by omega⟩
  change 59 ∣ derMod 118 (m%118)
  rw [← der_period _ _ (by decide) (by decide)]
  exact (Nat.dvd_mod_iff (by decide : 59 ∣ 118)).mpr h

theorem bound {m : ℕ} (hm : D m ≠ 0) (h : 0 < padicValNat 59 (D m)) :
    59 ^ padicValNat 59 (D m) ≤ m := by
  have r := residue m (padicValNat.dvd_of_ne_zero h.ne')
  have lg : 2 ≤ m := by
    by_contra! e
    obtain rfl : m = 1 := by omega
    exact hm (by decide)
  obtain ⟨k,rfl⟩ : ∃ k, m=k+2 := ⟨m-2,by omega⟩
  have u : ¬59 ∣ D k + D (k+1) := by
    have d : 59 ∣ 118 := by decide
    rw [← (Nat.dvd_mod_iff d),Nat.add_mod,der_period 118 _ (by decide) (by decide),
      der_period 118 _ (by decide) (by decide)]
    rcases r with r|r
    · rw [show k%118=117 by omega,show (k+1)%118=0 by omega]
      decide +kernel
    · rw [show k%118=58 by omega,show (k+1)%118=59 by omega]
      decide +kernel
  rw [numDerangements_add_two,padicValNat.mul (by omega) (by intro e; rw [e] at u; simp at u),
    padicValNat.eq_zero_of_not_dvd u,add_zero]
  exact (Nat.le_of_dvd (by omega : 0 < k+1) pow_padicValNat_dvd).trans (by omega)

structure Strong (T : ℕ) : Prop where
  high : 4 ≤ padicValNat 59 T
  two : 1 ≤ padicValNat 2 T
  low : padicValNat 2 T ≤ padicValNat 59 T
  small : T^2 ≤ (59 ^ padicValNat 59 T)^3

theorem family {L : ℕ} (h : 9 ≤ L) : Strong (Family.N L) := by
  have a : padicValNat 2 (Family.N L) = L := by
    rw [← Nat.factorization_def _ Nat.prime_two,(Family.valuations L).1]
  have b : padicValNat 59 (Family.N L) = 1000*L+1 := by
    rw [← Nat.factorization_def _ (by decide : Nat.Prime 59),(Family.valuations L).2]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [b]
  obtain ⟨c,_,hc,_,e⟩ := Family.multiplier L
  have ub : c ≤ 59^300 := hc.le.trans (by decide +kernel)
  rw [e,Family.scale]
  calc
    _ ≤ (59^L * 59^(1000*L+1) * 59^300)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by decide) _)) ub) _
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

variable {T m : ℕ}

theorem Strong.pow (t : Strong T) {d : ℕ} (hd : 0 < d) : Strong (T^d) := by
  constructor <;> simp only [padicValNat.pow]
  · exact t.high.trans (Nat.le_mul_of_pos_left _ hd)
  · exact t.two.trans (Nat.le_mul_of_pos_left _ hd)
  · exact Nat.mul_le_mul_left _ t.low
  · rw [← pow_mul T,mul_comm d 2,pow_mul T,mul_comm d (padicValNat 59 T),pow_mul (59:ℕ),
      ← pow_mul (59 ^ padicValNat 59 T),mul_comm d 3,pow_mul (59 ^ padicValNat 59 T)]
    exact Nat.pow_le_pow_left t.small _

theorem Strong.big (t : Strong T) : 59^4 ≤ T :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (by intro e; have := t.high; simp [e] at this))
    ((padicValNat_dvd_iff_le (by intro e; have := t.high; simp [e] at this)).mpr t.high)

theorem Strong.input (t : Strong T) (hm : D m ≠ 0)
    (g : padicValNat 59 T ≤ padicValNat 59 (D m)) : 10000 ≤ m ∧ T^2 ≤ m^3 := by
  have l := bound hm (lt_of_lt_of_le (by have := t.high; omega) g)
  have w := (Nat.pow_le_pow_right (by decide : 0 < 59) g).trans l
  exact ⟨le_trans (by decide : 10000 ≤ 59^4)
    ((Nat.pow_le_pow_right (by decide) t.high).trans w),t.small.trans (Nat.pow_le_pow_left w _)⟩

end ThreeFours.QDomain.Der


namespace ThreeFours.Cancel.Window
open Nat
local notation "D" => numDerangements

/-- Only the last k steps of the recurrence matter modulo a divisor of k!. -/
def lastSteps (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _+1, 0 => 1%m
  | k+1, n+1 => ((n+1) * lastSteps m k n + (if n%2=0 then m-1 else 1)) % m

theorem error (m : ℕ) (hm : 0 < m) (k n : ℕ) :
    (D n : ZMod m) = lastSteps m k n + (n.descFactorial k : ZMod m) * D (n-k) := by
  induction k generalizing n with
  | zero => simp [lastSteps]
  | succ k ih =>
    cases n with
    | zero => simp [lastSteps,ZMod.natCast_mod]
    | succ n =>
      have h := congrArg (Int.cast : ℤ → ZMod m) (numDerangements_succ n)
      push_cast at h
      rw [h,ih,lastSteps,ZMod.natCast_mod,succ_descFactorial_succ,Nat.succ_sub_succ_eq_sub]
      push_cast
      split_ifs with he
      · rw [(Nat.even_iff.mpr he).neg_one_pow,Nat.cast_sub hm,ZMod.natCast_self]
        ring
      · rw [(show Odd n from Nat.odd_iff.mpr (by omega)).neg_one_pow]
        ring

theorem short (m : ℕ) (hm : 0 < m) (he : Even m) (k : ℕ) (d : m ∣ k.factorial)
    {n r : ℕ} (e : n ≡ r [MOD m]) :
    D n ≡ lastSteps m k r [MOD m] := by
  have g : D n ≡ D r [MOD m] := by
    change D n % m = D r % m
    rw [der_period m n hm he,der_period m r hm he,show n%m=r%m from e]
  refine g.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
  rw [error m hm k r,(ZMod.natCast_eq_zero_iff _ _).mpr
    (dvd_trans d (Nat.factorial_dvd_descFactorial r k)),zero_mul,add_zero]

def M : ℕ := 134217728
def states : List ℕ :=
  [0, 1, 2, 3, 4, 6, 9, 24, 265, 720, 131073, 133496, 362880, 524288, 1048577, 1479408, 2686977,
   4480768, 5372928, 5424512, 6291456, 6815745, 7340032, 7864320, 7936000, 8388608, 8675328,
   10485761, 11534336, 12661329, 13482944, 13516801, 13926401, 14956032, 15073280, 15728640,
   16777217, 16844800, 17010689, 18087937, 18485505, 20028929, 22790144, 22898689, 23045632,
   23068672, 24182785, 25165824, 26214401, 29188096, 29360128, 29648897, 30677760, 32219137,
   32964608, 33341440, 33488896, 33554432, 33554433, 33816577, 34588929, 34979840, 35913729,
   36799233, 36962304, 37167104, 41680896, 41943041, 41949792, 42063872, 42091009, 42363393,
   42795009, 43046912, 43941889, 44146305, 44771329, 44806401, 45413249, 46541313, 46705313,
   48463873, 49012737, 50331648, 50331649, 50902016, 52428800, 53379073, 53581616, 53966976,
   54115520, 55365665, 55705600, 56463584, 58064896, 58720257, 61804161, 62488576, 62914560,
   63832064, 63963137, 64880641, 65437816, 65914881, 66489344, 66846720, 67108864, 67108865,
   68485120, 69477312, 71303169, 71868417, 71991297, 72168704, 72351744, 73400320, 75469312,
   75497473, 76928321, 77145089, 77594625, 77598721, 77856769, 77981184, 78143488, 79691776,
   79937536, 80216065, 80248832, 80926080, 81080321, 81506961, 82532865, 83886080, 83886081,
   84230145, 84340736, 84672512, 85594113, 86392833, 86425601, 88080385, 89466561, 89587712,
   91454464, 92274688, 92635136, 92976896, 94109696, 94968832, 95158273, 95408000, 96366592,
   96468992, 96676865, 96687872, 97808384, 98041856, 98230272, 100049921, 100663296, 100663297,
   101490689, 101711873, 102236160, 102367233, 102760449, 103284737, 103948289, 104529920,
   104824832, 104857601, 106334448, 107707969, 108003328, 108594305, 109051905, 110155329,
   110640736, 111345665, 111587328, 112687104, 112721921, 113246209, 113508833, 114819072,
   115343360, 115998721, 116248577, 116887040, 117440512, 117683488, 117719041, 117815297,
   118554625, 119392064, 119930880, 120193025, 120237313, 120586241, 121634816, 122572800,
   124256257, 124311697, 125140992, 125829120, 127926273, 129449984, 129885857, 130188289,
   132120577, 133927937]

def step (r : ℕ) : ℕ := lastSteps M 32 r

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem check : ∀ r ∈ states,
    step r ∈ states ∧
    (r%8 = 0 ∨ r%8 = 1 → 45*step r%M = 0 ∨ 45*step r%M = 45 ∨ 1080 < 45*step r%M) ∧
    step r%M ≠ factorial 6%M ∧ step r%M ≠ factorial 9%M ∧ step r%M ≠ factorial 24%M := by
  decide +kernel

theorem project {n r : ℕ} (e : n ≡ r [MOD M]) : D n ≡ step r [MOD M] :=
  short M (by decide) (by decide) 32 (by decide +kernel) e

theorem locate {a : ℕ} (w : Writes 1 a) : ∃ r ∈ states, a ≡ r [MOD M] :=
  QDomain.Checks.natural (dvd_trans (by decide +kernel : M ∣ factorial 32)
    (factorial_dvd_factorial (by decide : 32 ≤ 265))) (by decide +kernel)
    (fun r hr _ e => ⟨step r,(check r hr).1,project e⟩) w

theorem avoid {a : ℕ} (w : Writes 1 a) (ha : 8 ≤ a) :
    (45*D a%M = 0 ∨ 45*D a%M = 45 ∨ 1080 < 45*D a%M) ∧
    D a%M ≠ factorial 6%M ∧ D a%M ≠ factorial 9%M ∧ D a%M ≠ factorial 24%M := by
  obtain ⟨r,hr,e⟩ := locate w
  have er : a%8 = r%8 := e.of_dvd (by decide : 8 ∣ M)
  have he := w.oneShape.natural.mod8 ha
  have h := project e
  rw [show 45*D a%M = 45*step r%M from h.mul_left 45,show D a%M=step r%M from h]
  exact ⟨(check r hr).2.1 (by omega),(check r hr).2.2⟩

end ThreeFours.Cancel.Window

/-! If two different one-digit magnitudes have matching valuations at
2 and 59, their difference has bounded 2-adic divisibility. -/
namespace ThreeFours.Cancel
open Nat
local notation "D" => numDerangements

theorem der_low {a : ℕ} (h : 6 ≤ a) : 4 * padicValNat 2 (D a) ≤ a + 8 := by
  have est (k : ℕ) : 4*k ≤ 2^k + 8 := by
    induction k with
    | zero => decide
    | succ k ih =>
      by_cases hk : k ≤ 2
      · interval_cases k <;> decide
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
      rw [pow_succ]
      omega
  have := est (padicValNat 2 (D a))
  have := der_2 h
  omega

theorem big_gap {a b : ℕ} {Y : ℚ} (wa : Writes 1 a) (g : Entry b Y)
    (ha : 1000 ≤ a) (lt : b < a) : 2*b ≤ a := by
  by_cases hb : 265 ≤ b
  · have := digit_gap wa (g.big (by omega)).2.1 (by omega) lt; omega
  omega

private theorem diff_nat {n m k : ℕ} (lt : m < n)
    (le : (k:ℤ) ≤ padicValRat 2 ((n:ℚ)-m)) : m ≡ n [MOD 2^k] := by
  rw [← Nat.cast_sub lt.le, padicValRat.of_nat] at le
  exact (Nat.modEq_iff_dvd' lt.le).mpr
    ((padicValNat_dvd_iff_le (by omega : n-m ≠ 0)).mpr (by exact_mod_cast le))

private theorem diff_scaled {X Y : ℚ} {m n k : ℕ} (ex : 45*X = n) (ey : 45*Y = m)
    (lt : Y < X) (le : (k:ℤ) ≤ padicValRat 2 (X-Y)) : m ≡ n [MOD 2^k] := by
  have mn : m < n := by exact_mod_cast (show (m:ℚ) < n by linarith)
  apply diff_nat mn
  have z : padicValRat 2 45 = 0 := by
    simpa using (show padicValRat 2 (45:ℕ) = 0 by
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (by decide)]; rfl)
  rw [← ex,← ey,← mul_sub,padicValRat.mul (by decide) (sub_ne_zero.mpr lt.ne'),z,zero_add]
  exact le

private theorem small_gap {a k : ℕ} (w : Writes 1 a) (ha : 1000 ≤ a)
    {Y : ℚ} (g : Entry 0 Y) (lt : Y < D a)
    (le : (k:ℤ) ≤ padicValRat 2 ((D a:ℚ)-Y)) : 2^k ≤ 2*a + 134217728 := by
  by_cases l : k < 27
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 27 by omega)
    omega
  obtain ⟨m,hm⟩ := g.scaled
  have lo : 1 ≤ m := by exact_mod_cast (show (1:ℚ) ≤ m by linarith [g.bounds.1])
  have hi : m ≤ 1080 := by
    have := g.bounds.2.1
    norm_num at this
    exact_mod_cast (show (m:ℚ) ≤ 1080 by linarith)
  have hc : m%Window.M = 45*D a%Window.M :=
    (diff_scaled (n := 45*D a) (by push_cast; rfl) hm lt le).of_dvd
      (show 2^27 ∣ 2^k from Nat.pow_dvd_pow 2 (by omega : 27 ≤ k))
  have hs := (Window.avoid w (by omega)).1
  rw [Nat.mod_eq_of_lt (by unfold Window.M; omega : m < Window.M)] at hc
  have eq : m = 45 := by omega
  have one : Y = 1 := by rw [eq] at hm; norm_num at hm; linarith
  have hlt : D 0 < D a := by
    rw [one] at lt
    exact_mod_cast (show (↑(D 0):ℚ) < D a by simpa using lt)
  exact (der_diff w (.inl rfl) (by omega) (.inl rfl) (by omega)
    (diff_nat hlt (by simpa [one] using le))).trans (by omega)

private theorem large_gap {a b k : ℕ} {X Y : ℚ}
    (x : Entry a X) (y : Entry b Y) (ha : 10000 ≤ a) (lt : Y < X)
    (e : padicValRat 2 X = padicValRat 2 Y) (r : padicValRat 59 X = padicValRat 59 Y)
    (le : (k:ℤ) ≤ padicValRat 2 (X-Y)) : 2^k ≤ 2*a + 134217728 := by
  have hi := x.index_le y lt.le
  obtain ⟨ax,wa,u,_,_⟩ := x.big (by omega)
  rcases u with rfl|rfl
  · rw [padicValRat.of_nat] at e
    have fa := fact2 a
    rcases Nat.eq_zero_or_pos b with rfl|hb
    · have := y.val (.inl rfl : 2 = 2 ∨ 2 = 59)
      omega
    obtain ⟨by',_,v,_,_⟩ := y.big hb
    rcases v with rfl|rfl
    · have l : b < a := hi.lt_of_ne (by rintro rfl; exact lt_irrefl _ lt)
      have := big_gap wa y (by omega) l
      rw [padicValRat.of_nat] at e
      have := padicValNat_factorial_lt_of_ne_zero 2 hb.ne'
      omega
    · rw [padicValRat.of_nat] at e
      have := der_low by'
      omega
  · rcases Nat.eq_zero_or_pos b with rfl|hb
    · exact small_gap wa (by omega) y lt le
    obtain ⟨by',wb,v,_,_⟩ := y.big hb
    rcases v with rfl|rfl
    · rw [padicValRat.of_nat,padicValRat.of_nat] at e r
      by_cases hl : 265 ≤ b
      · have := mixed_ne wa wb ax hl (by omega)
        omega
      have sm := wb.oneShape.natural.size
      by_cases small : k < 27
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 27 by omega)
        omega
      have l : b.factorial < D a := by exact_mod_cast lt
      have c : b.factorial%Window.M = D a%Window.M :=
        (diff_nat l le).of_dvd (show 2^27 ∣ 2^k from Nat.pow_dvd_pow 2 (by omega : 27 ≤ k))
      obtain ⟨i,j,k'⟩ := (Window.avoid wa (by omega)).2
      obtain rfl|rfl|rfl : b = 6 ∨ b = 9 ∨ b = 24 := by omega
      · exact (i c.symm).elim
      · exact (j c.symm).elim
      · exact (k' c.symm).elim
    · have l : b < a := hi.lt_of_ne (by rintro rfl; exact lt_irrefl _ lt)
      have hl : D b < D a := by exact_mod_cast lt
      exact (der_diff wa (.inr wb) (by omega) (.inr by') l (diff_nat hl le)).trans (by omega)

noncomputable def closeBound := 134217728 + 1080 * (10000:ℕ).factorial

theorem closeBound_eq : closeBound = 134217728 + 1080 * (10000:ℕ).factorial := rfl

/-- One constant works for all root depths and arbitrarily long unary chains. -/
theorem close_bound_explicit : ∃ C : ℕ, C = closeBound ∧ ∀ {a b k : ℕ} {X Y : ℚ}, Entry a X → Entry b Y → Y < X →
    padicValRat 2 X = padicValRat 2 Y → padicValRat 59 X = padicValRat 59 Y →
    (k:ℤ) ≤ padicValRat 2 (X-Y) → 2^k ≤ 2*a + C := by
  refine ⟨closeBound,rfl,?_⟩
  intro a b k X Y x y lt e r le
  rw [closeBound_eq]
  let R : ℕ := 10000
  by_cases ha : R < a
  · exact (large_gap x y (by dsimp [R] at ha; omega) lt e r le).trans (by omega)
  obtain ⟨n,ex⟩ := x.scaled
  obtain ⟨m,ey⟩ := y.scaled
  have hc := diff_scaled ex ey lt le
  have mn : m < n := by exact_mod_cast (show (m:ℚ) < n by linarith)
  have bound : n ≤ 1080*R.factorial := by
    have up : (a.factorial:ℚ) ≤ R.factorial := by exact_mod_cast Nat.factorial_le (le_of_not_gt ha)
    exact_mod_cast (show (n:ℚ) ≤ 1080*R.factorial by linarith [x.bounds.2.1])
  have := Nat.le_of_dvd (by omega : 0 < n-m) ((Nat.modEq_iff_dvd' mn.le).mp hc)
  dsimp [R] at bound
  omega

attribute [irreducible] closeBound

end ThreeFours.Cancel

/-! A subfactorial divisible by the target cannot be the target
times another factorial or subfactorial, even with arbitrary inputs. -/
namespace ThreeFours.QDomain.Der
open Nat
local notation "D" => numDerangements
local instance qdg59 : Fact (Nat.Prime 59) := ⟨by decide⟩
variable {T m a : ℕ}

theorem Strong.pos (t : Strong T) : 0 < T := by have := t.big; omega

private theorem skip (hm : 10000 ≤ m) (g : T^2 ≤ m^3) :
    T*(m-2).factorial < D m := by
  have bound : 3*T < m*(m-1) := by
    have u := Nat.pow_le_pow_left (show m ≤ 2*(m-1) by omega) 2
    have p := Nat.mul_le_mul_left (m^2) u
    have a := Nat.mul_lt_mul_of_pos_right (show 36 < m by omega) (by positivity : 0 < m^3)
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    nlinarith only [p,a,this,g]
  have z := Nat.mul_lt_mul_of_pos_right bound (Nat.factorial_pos (m-2))
  have e : m*(m-1)*(m-2).factorial = m.factorial := by
    obtain ⟨j,rfl⟩ : ∃ j, m=j+2 := ⟨m-2,by omega⟩
    rw [factorial_succ (j+1),factorial_succ j,mul_assoc]
    rfl
  rw [e,mul_assoc] at z
  have := der_bounds (show 3 ≤ m by omega)
  omega

theorem no_der_ratio {b : ℕ} (t : Strong T) (hb : 0 < b) (h : UnaryPair a b)
    (e : D m = T*b) : False := by
  have hn := t.pos
  have nz : D m ≠ 0 := by rw [e]; positivity
  obtain ⟨hm,g⟩ := t.input nz (by rw [e,padicValNat.mul hn.ne' hb.ne']; omega)
  have f := skip hm g
  have d := der_bounds (show 3 ≤ m by omega)
  have lo : m-2 < a := by
    by_contra! hl
    have le : b ≤ a.factorial := by
      rcases h with rfl|rfl
      · exact le_rfl
      · by_cases ha : 3 ≤ a
        · have := der_bounds ha; omega
        · interval_cases a <;> decide
    exact f.not_ge (e.le.trans (Nat.mul_le_mul_left _ (le.trans (Nat.factorial_le hl))))
  have up : a < m := by
    by_contra! hl
    have := Nat.factorial_le hl
    have := (h.bounds (by omega)).1
    have := Nat.mul_lt_mul_of_pos_right (by have := t.big; omega : 3 < T) hb
    omega
  obtain ⟨i,rfl⟩ : ∃ i, m=i+3 := ⟨m-3,by omega⟩
  obtain rfl : a = i+2 := by omega
  have dv : i+1 ∣ b := by
    rcases h with rfl|rfl
    · exact Nat.dvd_factorial (by omega) (by omega)
    rw [numDerangements_add_two]; exact dvd_mul_right _ _
  have p := dvd_mul_of_dvd_right dv T
  rw [← e] at p
  have ev : 2 ∣ D (i+3) := by
    rw [e]
    exact dvd_mul_of_dvd_left (padicValNat.dvd_of_ne_zero (show padicValNat 2 T ≠ 0 from
      (show 0 < padicValNat 2 T from t.two).ne')) _
  have f := Cancel.der_odd (show (i+3)%2 = 1 by have := Cancel.derParity (i+3); omega)
  change D (i+3)+1 = (i+3)*D (i+2) at f
  have v : i+1 ∣ D (i+3)+1 := by
    rw [f,numDerangements_add_two i]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right p).mp v)
  omega

theorem no_reverse_fact (t : Strong T) (e : a.factorial = T * D m) : False := by
  have hm : D m ≠ 0 := by intro z; rw [z,mul_zero] at e; exact Nat.factorial_ne_zero _ e
  have lo := t.low
  have hi := t.high
  have f := Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 59) a
  rw [Nat.factorization_def _ (by decide : Nat.Prime 59),e,padicValNat.mul t.pos.ne' hm] at f
  have big := Cancel.fact2 a
  rw [e,padicValNat.mul t.pos.ne' hm] at big
  by_cases sm : m < 6
  · have u : padicValNat 2 (D m) ≤ 5 := by interval_cases m <;> decide +kernel
    omega
  have sub := Cancel.der_low (show 6 ≤ m by omega)
  have le : m ≤ a := by
    by_contra! h
    have hi := (Nat.factorial_le (show a+1 ≤ m by omega)).trans (der_bounds (by omega : 3 ≤ m)).1
    rw [Nat.factorial_succ] at hi
    have g : D m ≤ a.factorial := by rw [e]; exact Nat.le_mul_of_pos_left _ t.pos
    have := Nat.mul_lt_mul_of_pos_right (show 3 < a+1 by omega) (Nat.factorial_pos a)
    omega
  omega

end ThreeFours.QDomain.Der

/-! Separating the inner operations in the additive case. -/
namespace ThreeFours.QDomain
namespace Sieve
open Checks
variable {x y u : ℚ}

theorem Mark.sum (wx : Atom x) (wy : Atom y) : Mark (x+y) false :=
  ok.1.sum side_neg right wx wy

theorem Mark.mul (wx : Atom x) (wy : Atom y) : Mark (x*y) false :=
  ok.1.mul side_neg right wx wy

theorem Mark.fact (m : ℕ) : Mark m.factorial false :=
  Marked.factorial (by decide : M ∣ Nat.factorial 61) fact_right m

theorem Mark.lit (h : Literal 2 u) : Mark u false :=
  Marked.literal ps (by decide +kernel) h

end Sieve
end ThreeFours.QDomain

/-! ## The affine and multiplicative relations -/
namespace ThreeFours.QDomain.Table

def Digit (X : ℚ) : Prop := 0 ≤ X ∧ Atom X

def EitherSign (B X Y : ℚ) : Prop := B = |X+Y| ∨ B = |X-Y|

def Scale (T Z B : ℚ) : Prop := T = B*Z ∨ B = T*Z ∨ Z = T*B

/-- B is a rational power of X, expressed with integer powers only. -/
def Power (B X : ℚ) : Prop := ∃ (j : ℤ) (m : ℕ), 0 < m ∧ B^m = X^j

end ThreeFours.QDomain.Table

namespace ThreeFours.QDomain
theorem Table.EitherSign.cut {T Z B : ℚ} (sg : Table.EitherSign B T Z) (hz : Table.Digit Z) :
    ∃ z, Atom z ∧ |B| = |T+z| := by
  rcases sg with u|u
  · exact ⟨Z,hz.2,by rw [u,abs_abs]⟩
  exact ⟨-Z,hz.2.neg,by rw [u,abs_abs,sub_eq_add_neg]⟩

end ThreeFours.QDomain

/-! One joint projection for detecting high values in a ratio or a sum.
Scaling by 45 clears every possible one-digit denominator. -/
namespace ThreeFours.QDomain.Growth
open Nat Checks Depth Cancel
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
variable {X Y : ℚ} {n m : ℕ}

private def ps := [16,31,59,199]
private def c : Chart := ⟨ps,eval% edges ps,[],
    eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
private theorem cl : c.Closed := by decide +kernel

private theorem residue (h : Table.Digit X) (e : 45*X = n) :
    ∃ a ∈ c.mag, n ≡ 45*a [MOD c.M] := by
  obtain ⟨a,ma,ha⟩ := cl.digit h.2
  rw [abs_of_nonneg h.1] at ha
  have g := (Rep.nat 45).mul ha
  rw [show (↑(45:ℕ):ℚ)=45 by norm_num,e] at g
  exact ⟨a,ma,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    rw [Nat.cast_mul]; exact (Rep.nat _).unique g)⟩

private theorem cancel : ∀ a ∈ c.mag, ∀ b ∈ c.mag,
    16 ∣ 45*a+45*b → (199 ∣ 45*a+45*b ∨ 59 ∣ 45*a+45*b) → 199 ∣ 45*a := by
  decide +kernel

theorem val45 (q : ℕ) (h : q=2 ∨ q=59 ∨ q=199) :
    padicValRat q 45 = 0 := by rcases h with rfl|rfl|rfl <;> decide +kernel

theorem scaled_val {n : ℕ} (h : 45*X = n) (nx : 0 < X)
    {q : ℕ} [Fact q.Prime] (hq : q=2 ∨ q=59 ∨ q=199) :
    padicValRat q X = padicValNat q n := by
  have t := congrArg (padicValRat q) h
  rwa [padicValRat.mul (by decide) nx.ne',val45 _ hq,zero_add,padicValRat.of_nat] at t

private theorem large_of_dvd (e : 45*X = n) (nx : 0 < X) (d : 199 ∣ n) : 0 < p X := by
  have nz : n ≠ 0 := by intro h; rw [h,Nat.cast_zero] at e; linarith
  unfold p
  rw [scaled_val e nx (.inr (.inr rfl))]
  have := (dvd_iff_padicValNat_ne_zero nz).mp d
  omega

theorem high (hy : Table.Digit Y) (ny : 0 < Y) (h : Rep Y (0:ZMod 31)) : 0 < p Y := by
  obtain ⟨_,u⟩ := entry_of_write hy.2.real ny
  obtain ⟨m,e⟩ := u.scaled
  obtain ⟨a,ma,ha⟩ := cl.digit hy.2
  rw [abs_of_pos ny] at ha
  have zero := (ha.project (by decide : 31 ∣ c.M)).unique h
  have step : ∀ a ∈ c.mag, (a:ZMod 31) = 0 → (a:ZMod 199) = 0 := by decide +kernel
  have v := ha.project (by decide : 199 ∣ c.M)
  rw [step a ma zero] at v
  have g := (Rep.nat 45).mul v
  rw [show (↑(45:ℕ):ℚ)=45 by norm_num,e,mul_zero] at g
  exact large_of_dvd e ny ((ZMod.natCast_eq_zero_iff _ _).mp ((Rep.nat _).unique g))

theorem cancel_high (hx : Table.Digit X) (hy : Table.Digit Y)
    (ex : 45*X=n) (ey : 45*Y=m) (nx : 0 < X)
    (bits : 16 ∣ n+m) (u : 199 ∣ n+m ∨ 59 ∣ n+m) : 0 < p X := by
  obtain ⟨a,ma,ha⟩ := residue hx ex
  obtain ⟨b,mb,hb⟩ := residue hy ey
  have h := ha.add hb
  apply large_of_dvd ex nx
  rw [ha.dvd_iff (by decide : 199 ∣ c.M)]
  exact cancel a ma b mb ((h.dvd_iff (by decide : 16 ∣ c.M)).mp bits)
    (u.imp (h.dvd_iff (by decide : 199 ∣ c.M)).mp (h.dvd_iff (by decide : 59 ∣ c.M)).mp)

end ThreeFours.QDomain.Growth

namespace ThreeFours.QDomain.HSet
open Checks Depth
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
def ps := [2,11,13,131]
def atlas : Chart := ⟨ps,eval% edges ps,eval% Depth.targets ps,
    eval% frac ps 2 5,eval% frac ps 4 9,eval% frac ps 2 3⟩
theorem ok : atlas.Good := by decide +kernel
abbrev M := atlas.M
abbrev mag := atlas.mag
abbrev V := ZMod M
abbrev ts := atlas.ts

end ThreeFours.QDomain.HSet

/-! Division of two high one-digit values. Removing the factorial
leaves a factor divisible by 11 after every nonempty pair of steps,
and in fixed subgroups at 13 and 131. -/
namespace ThreeFours.QDomain.HSet
open Nat Checks
open Cancel (hop hop_iter)

def Normal (c : ℕ) : Prop :=
  (c=1 ∨ (c:ZMod 11)=0) ∧ (c:ZMod 13)^4=1 ∧ (c:ZMod 131)^10=1

theorem advance {t : ℕ} (ht : 265 ≤ t) (div : M ∣ t) :
    ∃ c : ℕ, hop t = t*c ∧ (c:ZMod 11)=0 ∧ (c:ZMod 13)^4=1 ∧ (c:ZMod 131)^10=1 := by
  obtain ⟨c,h,_,v⟩ := Cancel.multiplier ht (dvd_trans (by decide : 2 ∣ M) div)
  refine ⟨c,h,?_⟩
  have get (q : ℕ) (hq : 0 < q) (d : 2*q ∣ M) := v q hq (dvd_trans d div)
  rw [get 11 (by decide) (by decide),get 13 (by decide) (by decide),
    get 131 (by decide) (by decide)]
  decide +kernel

theorem factor {t : ℕ} (ht : 265 ≤ t) (dv : M ∣ t) (k : ℕ) :
    ∃ c : ℕ, (hop^[k]) t = t*c ∧ Normal c := by
  induction k with
  | zero => exact ⟨1,by simp,by simp [Normal]⟩
  | succ k ih =>
    obtain ⟨c,e,_,a,b⟩ := ih
    have big := (hop_iter ht (dvd_trans (by decide : 2 ∣ M) dv) k).1
    obtain ⟨u,f,g,h,i⟩ := advance big (by rw [e]; exact dvd_mul_of_dvd_left dv _)
    refine ⟨c*u,?_,?_⟩
    · rw [Function.iterate_succ_apply',f,e,mul_assoc]
    · simp [Normal,Nat.cast_mul,g,mul_pow,a,b,h,i]

theorem normal {X : ℚ} (hx : Table.Digit X) (hp : 0 < p X) :
    ∃ b c : ℕ, Writes 1 b ∧ 265 ≤ b ∧ p X = f199 b ∧
      X = (hop^[c]) b.factorial := by
  have f := magnitude hx.2
  rw [abs_of_nonneg hx.1] at f
  rcases f with ⟨n,w,rfl⟩|rfl|rfl|rfl
  · unfold p at *
    rw [padicValRat.of_nat,← Nat.factorization_def _ (by norm_num : Nat.Prime 199)] at hp ⊢
    obtain ⟨b,c,a,h,d,_,e⟩ := Cancel.orbit w (.inl (by omega))
    exact ⟨b,c,a,h,by exact_mod_cast d,by exact_mod_cast e⟩
  all_goals exact (False.elim ((by decide +kernel : ¬ _) hp))

theorem same_orbit {X Y : ℚ} (hx : Table.Digit X) (hy : Table.Digit Y)
    (py : 0 < p Y) (pe : p X = p Y) :
    ∃ a i j : ℕ, 265 ≤ a ∧ X = (hop^[i]) a.factorial ∧ Y = (hop^[j]) a.factorial := by
  obtain ⟨a,i,wa,ha,pa,eq⟩ := normal hx (pe.symm ▸ py)
  obtain ⟨d,j,wd,hd,pd,er⟩ := normal hy py
  obtain rfl : a=d := by
    rcases lt_trichotomy a d with l|l|l
    · have := seed_gap wa wd ha l; omega
    · exact l
    · have := seed_gap wd wa hd l; omega
  exact ⟨a,i,j,ha,eq,er⟩

private def f11 := ZMod.castHom (by decide : 11 ∣ M) (ZMod 11)
private def f13 := ZMod.castHom (by decide : 13 ∣ M) (ZMod 13)
private def f131 := ZMod.castHom (by decide : 131 ∣ M) (ZMod 131)

private def Pass (b : V) : Prop :=
  b ≠ 1 ∧ b ≠ -1 ∧ (f11 b = 0 → f13 b ^ 4 = 1 → f131 b ^ 10 = 1 → False)

private instance : DecidablePred Pass := fun b => by unfold Pass; infer_instance

private theorem flip {b : V} (h : Pass b) : Pass (-b) := by
  refine ⟨by simpa [neg_eq_iff_eq_neg] using h.2.1,by simpa using h.1,?_⟩
  simp only [map_neg,neg_eq_zero,(by decide : Even 4).neg_pow,(by decide : Even 10).neg_pow]
  exact h.2.2

private theorem check : ∀ t ∈ ts, ∀ z ∈ mag,
    Depth.Fibre Pass ((t:V)+z) ∧ Depth.Fibre Pass ((t:V)-z) := by
  iterate 4 all_goals apply List.forall_mem_of_halves
  all_goals decide +kernel

private theorem reject {U : ℚ} {b : V} {c : ℕ} (h : Pass b) (hb : Rep U b)
    (nc : Normal c) (eq : U = c ∨ U*c = 1) : False := by
  obtain ⟨one|zero,u,v⟩ := nc
  · have e : U = 1 := by simpa [one] using eq
    rw [e] at hb
    exact h.1 (hb.unique (by simpa using (Rep.nat (M:=M) 1)))
  rcases eq with e|e
  · rw [e] at hb
    have f := hb.unique (Rep.nat _)
    apply h.2.2
    · rw [f,map_natCast,zero]
    · rwa [f,map_natCast]
    · rwa [f,map_natCast]
  · have p := hb.mul (Rep.nat c)
    rw [e] at p
    have f := congrArg f11 (p.unique (by simpa using (Rep.nat (M:=M) 1) : Rep 1 (1:V)))
    rw [map_mul,map_natCast,zero,mul_zero,map_one] at f
    exact (by decide : (0:ZMod 11) ≠ 1) f

private theorem compare {a i j : ℕ} (ha : 265 ≤ a) (le : i ≤ j) :
    ∃ c : ℕ, (hop^[j]) a.factorial = (hop^[i]) a.factorial * c ∧ Normal c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have n : 265 ≤ a.factorial := ha.trans (Nat.self_le_factorial _)
  have dvd := dvd_trans (by decide +kernel : M ∣ (265:ℕ).factorial) (Nat.factorial_dvd_factorial ha)
  obtain ⟨c,e,_⟩ := factor n dvd i
  rw [add_comm,Function.iterate_add_apply]
  exact factor (hop_iter n (dvd_trans (by decide : 2 ∣ M) dvd) i).1
    (by rw [e]; exact dvd_mul_of_dvd_left dvd _) _

theorem same {L k s : ℕ} {Z B X Y : ℚ} (hl : 9 ≤ L) (hz : Table.Digit Z) (hb : 0 < B)
    (sg : Table.EitherSign B ((Family.N L:ℚ)^(2^k:ℕ)) Z)
    (hx : Table.Digit X) (hy : Table.Digit Y) (ny : 0 < Y) (e : B^(2^s:ℕ) = X/Y)
    (py : 0 < p Y) (pe : p X = p Y) : False := by
  obtain ⟨z,wz,cut⟩ := sg.cut hz
  obtain ⟨b,rep,hv⟩ := Depth.rectangle ok (test:=Pass) (fun _ => flip) check hl k s wz cut
  have rv := rep.pow (2^s:ℕ)
  obtain ⟨a,i,j,ha,eq,er⟩ := same_orbit hx hy py pe
  have nx := (div_pos_iff_of_pos_right ny).mp ((pow_pos hb (2^s:ℕ)).trans_eq e)
  rcases le_total j i with l|l
  · obtain ⟨c,f,g⟩ := compare ha l
    have F : X = Y*c := by rw [eq,er,f,Nat.cast_mul]
    exact reject hv rv g (.inl (by rw [e,F,mul_div_cancel_left₀ _ ny.ne']))
  · obtain ⟨c,f,g⟩ := compare ha l
    have F : Y = X*c := by rw [eq,er,f,Nat.cast_mul]
    exact reject hv rv g (.inr (by rw [e,div_mul_eq_mul_div,← F,div_self ny.ne']))

end ThreeFours.QDomain.HSet
