-- Adapted from @vjeranc's A166549 proof and the Left to Solve statement.
-- Consolidated namespaces, added the general first-hit theorem and adapted to Lean 4.34.
-- See LICENSE and NOTICE in this directory.
import Mathlib

/-!
# OEIS A166549: halving steps of Collatz trajectories of odd numbers

Source: https://oeis.org/A166549
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of halving steps of the Collatz `3x+1` map needed to reach `1` from `2n-1`
(`0, 5, 4, 11, 13, 10, 7, 12, 9, 14, 6, 11, 16, 70, …`), and A075680(n) is the number of
tripling (`3x+1`) steps in the same trajectory. Conjecture (V. Barbera):
`a(n) = ceiling(log_2((2n-1) * 3^A075680(n)))`.

Conventions:
* The Collatz map is `x ↦ x/2` for even `x` and `x ↦ 3x+1` for odd `x`, iterated from
  `m = 2n-1` until the first time it reaches `1`; for `m = 1` there are no steps.
* The step count `K` is the least `K` with `collatz^[K] m = 1`. The statement is conditional
  on the trajectory reaching `1` (both sequences are only defined then), and it is stated for
  every such `K` that is minimal.
* Among the iterates `collatz^[i] m` for `i < K`, the halving steps are those at even values and
  the tripling steps those at odd values.
* `ceiling(log_2 x)` for a positive integer `x` is `Nat.clog 2 x`, the least `e` with
  `x ≤ 2^e`.
* The index is `n ≥ 1`.
-/

namespace HalvingCount

/-- One step of the Collatz `3x+1` map. -/
def collatz (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

/-- Number of halving steps among the first `K` steps of the trajectory of `m`. -/
def halvings (m K : ℕ) : ℕ :=
  ((List.range K).filter fun i => (collatz^[i] m) % 2 = 0).length

/-- Number of tripling (`3x+1`) steps among the first `K` steps of the trajectory of `m`. -/
def triplings (m K : ℕ) : ℕ :=
  ((List.range K).filter fun i => (collatz^[i] m) % 2 = 1).length

end HalvingCount

-- Credit: @vjeranc with Codex
-- Source: https://oeis.org/A166549

/-!
# The halving count in OEIS A166549

For a path from x to its first 1 with h halvings and t triplings we show
x * 3^t ≤ 2^h < 2 * x * 3^t. This gives the ceiling formula, including x = 1.

* Up to and including the cutoff, check 100 * 2^h ≤ 126 * x * 3^t by packed integer arithmetic.
* Before the first visit to [1,393216], the inputs are distinct. Bound the sum
  of 1/y over odd inputs by 137/100. The cost in the residue is at most
  exp(137/300) < 100/63, and (100/63) * (126/100) = 2.
* The sum bound uses two telescoping estimates. One runs along the actual path.
  The other averages over all parity words, bounding the total charge available
  across every dyadic interval. Both finite certificates are checked in Lean.

Background and credit
* Nikzad, Frinkle and Bagherzadeh, Corollary 3.10, equation (55), gives
  the halving formula. Their Theorem 2.23 bounds the residue by 4/3.
  Here the weaker constant 2 allows much smaller finite checks.
  https://hexagonmath.org/2611.00033v1
* jh005479-sudo pointed out the application to this sequence.
  https://lefttosolve.com/p/oeis-a166549/agent.txt
* Plasma AI, rounded potentials on parity words.
  https://github.com/plasma-ai/collatz/blob/e501190a82635e166e47e06e713026508bd8f32d/paper/checks/half_arc.py
* Related certificate arguments for relaxed paths in PRs 368327 and 368316.
  https://github.com/lefttosolve2/open-math-agents/pull/368327
  https://github.com/lefttosolve2/open-math-agents/pull/368316
-/

/-! ## Parity words and charges -/

open Finset
namespace HalvingCount

/-- Each shortcut step accounts for one halving. -/
def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

/-- First j parities in order, starting with the low bit. -/
def word : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1,x => x%2 + 2 * word j (T x)

/- Read a word backwards, starting with 66. Doubling at even steps
absorbs the change in 1/x. At odd steps subtract 12 to pay for 1/x.
Where the lower bound of 66 intervenes, the shortfall is toll v / 3.
Capping only the last 15 steps keeps the endpoint potential small. -/
def branch (b v : ℕ) := if b = 0 then 2*v else max 66 (2*v/3 - 12)
def cap (j v : ℕ) := if j < 15 then min 6144 v else v
def z : ℕ → ℕ → ℕ
  | 0, _ => 66
  | j+1,i => cap j (branch (i%2) (z j (i/2)))

def toll (v : ℕ) := 234 - 2*v
noncomputable def fee (j i : ℕ) : ℝ := if i % 2 = 0 then 0 else (toll (z j (i/2)) : ℝ) / 3

noncomputable def avg (j : ℕ) (g : ℕ → ℝ) := (∑ i ∈ range (2 ^ j), g i) / 2^j
def level (x : ℕ) := Nat.log 2 (x/6)
noncomputable def pot (x : ℕ) := (84/1000 : ℝ)*(z (level x) (word (level x) x) : ℝ) / (x : ℝ)
noncomputable def charge (x : ℕ) := if x % 3 = 0 then (0 : ℝ)
  else fee (level x - 1) (word (level x) x) / (x : ℝ)
end HalvingCount

/-! ## A certificate for the average remaining charge -/

open Finset
namespace HalvingCount

/- For 66 ≤ v < 1440, test the inequality in supermart after clearing denominators.
   To find the table, solve the equality with a little slack on 66 ≤ v < 720
   and round upwards. Only the exact inequalities enter the proof.
   The table stores the first 720 numerators divided by 12 in little-endian 32-bit slots.
   From 720 on, use 14256/(v+96). -/
def digitsU : ℕ := 0xdcda2b00dd375700dd4b2300dd74fd00dda9de00ddbdd200de846200deaeb300dec2d000df947a00dfe2d300dff71900e021f200e07e2600e0929500e14e9a00e179ef00e18e8800e1e0e900e2945e00e2a92100e2d50300e330a800e3459700e37d5a00e3a9bd00e3bed700e4a76f00e53fb700e554fd00e581f200e5dda700e5f31900e66f2d00e69ca700e6b24700e7811400e7c87b00e7de4800e80c5a00e8dd9d00e8f39800e95d0300e98b9f00e9a1c900e9dcd700eacac100eae11b00eb105400ebc16e00ebd7f700ec18f500ec48be00ec5f7800eccc1f00edd72500edee1000ee1e7c00ee61bd00ee78da00ef475c00ef785e00ef8fad00f0032400f0407200f057f400f0899f00f16b6000f1831600f26d3500f29f7b00f2b76500f3037000f3564100f36e6000f3a15600f48fde00f4a83300f5039700f5372f00f54fba00f62cdb00f689b100f6a27400f6d6c200f71c4a00f7354500f857a200f88c9900f8a5cc00f966c500f9cad000f9e43d00fa19f200fa97ba00fab16100fb7f8100fbb5e500fbcfc700fc3b5500fd54b300fd6ed100fda5fa00fe171300fe316d00fe74e400feacc300fec75b00ffc3550100a6b80100c18e0100fa3b010147d2010162e70101e0020102196d010234c301035c430103ac2c0103c7c3010402040104f7eb010513c30105a63c0105e1430105fd5e0106479401074aeb010767490107a3300108a41e0108c0c10109330401096fb901098ca1010a1102010b2a94010b47c3010b8562010bf0e0010c0e57010cf8db010d3750010d550f010ddd52010e2a97010e48a0010e880a010fde7c010ffccf0110d4330111147d0111331d0111a5f701125374011272610112b3a90113b07f0113cfba0114413b0114836e0114a2f80115823d0115eda101160d7b01163fa60116aa770116caa30118309d011869a801188a2701198a220119fe96011a1f69011a5054011b010e011b2237011c6e5a011cabe1011ccd61011d2300011e4d34011e6f0c011ebc65011f6656011f8887011fe0190120134d012035d9012195820122b27e0122d5660123323d0123afac0123d2f2012459b90124be4f0124e1f40126285c01269d540126c15a0126f722012847a301286c0b0128f00e01292b500129501d0129cc72012b4e58012b738a012bae12012cb8f8012cde91012d8e0b012dc675012dec77012eb7db012fd3dd012ffa49013062900130e1420131081a013291660132d5ee0132fd3401339ead013426ad01344e63013489ca01363098013658c0013753ec0137a23d0137cad8013854c30139051401392e250139a43e013b2909013b5292013bb91c013bf794013c2197013db833013efab8013f2537013f6a0a013fdfd901400ad60141b5340141fb66014226e30143888701441b6001444760014489540145ee7001461af4014795f401480a36014837420148c6e7014a15f7014a438c014abf00014bfc7e014c2a9f014cb82a014cfdb7014d2c67014ed347014fd969015008aa0150954d015162720151924701530485015367d80153984301550ef10155b5b20155e6b60156305e0157dfa1015811410159468201599b4c0159cd8c015a7945015c619d015c947f015cece9015e5b93015e8f1a015f4748015f9301015fc73101615b6a01630018016334f401639d1201641297016448210165f4aa01667aa40166b0e0016839e50168c2300168f92301695262016b6502016b9cae016cec12016d8176016db9df016e8247016feb130170243d0170c76e0172c616017300050173adaa0173ffb901743a710175fd0d01778e4f0177c9d401782f000178f2e301792f39017b4764017bb036017bed62017da1aa017e8ec1017eccc7017f28d10180f6ef018135d30182fe980183a9a80183e96f0184b8310186b1260186f1d501878e14018927ff0189699c018a3e71018a9d1b018adfaa018d5018018ec206018f058c018fadcf0190cb2201910fa60192cb1101936f690193b4ef0195342f0195cb780195efe201968562019910c601994215019b00d5019ba84e019bc845019ce7a0019f3d5a019f75a4019fdda801a1ee9d01a2456401a3552001a3bfa601a3e13201a65b2f01a84f9401a8c33301a977c301aa3e8501aac0a701ad05ec01ada81201adcb5301b023c701b0e2ba01b10fe901b1beb901b4786601b4a2ce01b66dae01b7812b01b7a64401b8f0c201badc3501bb5fa401bc0f9f01bed43d01bf0f0a01c0032401c0c40201c0eb1701c3e8af01c58e6a01c5da2101c69c7101c7ab3e01c844fb01cafbd001cb758001cb9ebb01ce779b01d0a7fa01d0dc5001d1724901d470b601d4a67601d7126e01d7e07801d80c0901da7d9201dd1a2e01dda8f701de6dcf01e0b12101e14c8201e36b9b01e42a1001e4582a01e7482a01e8f64f01e9b0b201eaebb601ed702501edd65a01f0627b01f14e5a01f17f3901f47ae501f681bd01f6c73b01f7b9c201fb251b01fb6fbe01fde67201feef5101ff1ed40201de760204be8f020524a10205a50c0208929302093285020bd79d020c7ac9020cbee70210754b0212a43f02135eb302147e310216ddf60217b181021b3b77021c225d021c5193021f60d402220cd702225f9c02236f410227265f02277e3a022a6be4022bca99022c0610022f25170232384202330f6c02342cc602379ded0238546f023b05aa023c2b7b023c64520240bf6d02431ce20243e5b3024597fc0248852002494372024d3103024e21ef024e5c0d02528d0e02558381025601fe02573adf025ba5ad025c118f025f35c60260cc960261101a0264eddf026892ca026963e3026aa030026e4a66026f372a027270640273a6f5027405100278eda3027b6ff8027c951e027e8b40028217100282e80b02877b9c0288e9fb0289305f028e0689029102dd029182f902931b220297e08902987617029c487b02a055b602a0cb2102a5852502a92ced02aa1ab002adb03502b2912802b36be202b7513c02bae65102bb5b4102c065ba02c3649102c4c2eb02c93a4f02cd147302ce5b7502d3082602d6c3cf02d709d902dcc00f02e0cbd202e1704402e56fb302eac0b602eb36c702ef8fa002f3ff8a02f49bd502fa4d3e02fe515802ffd10d0303ef750309bdf2030ab6ab030eedc80313b71b03140890031aae0d031ea72d0320414303254517032acc43032c61f5033183a303362b760336a1be033d63760341b06d034325be03484355034e6584034f8baf035540af035a71b1035b0de203623c6403668be8036852a5036d7a1d037438a70375ad5b037b395d0380ce2d0381593b03891912038d8d8a038f95070395abd6039c311e039e264903a47ebf03a9d6b603aa860a03b21f6403b79a0303bdacd003c4591f03cacbc103d0c34b03d7d23403ddd75203e3018e03eafff803f043bd03f6cc4c03fd4142040421ac040a327b0411308604181fdd041d375004255da1042aa6d6043191620439be430440930c04471ae4044f93310456304d045c72610464b41b046bdc0c0472a9b1047b1af0048256210488eb4e0491d0980498751f049f384b04a8501f04af5c3f04b6fcec04bfba3504c772c004ce796d04d7fbff04df94c104e660e004f0254904f7abcf04ff8d0e05093d2105115f8c0518a7be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def num (v : ℕ) := if v < 720 then 12*((digitsU >>> (32*v)) % 4294967296) else 14256
def den (v : ℕ) := if v < 720 then 10000000 else v + 96
noncomputable def U (v : ℕ) : ℝ := (num v : ℝ) / den v

theorem denom (v : ℕ) : 0 < (den v : ℝ) := by
  unfold den
  split <;> positivity

def test (v : ℕ) : Bool :=
  let a := branch 0 v
  let b := branch 1 v
  decide (3*num a * den b * den v + 3*num b * den a * den v + toll v * den a * den b * den v ≤
    6*num v * den a * den b)
def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

lemma every_spec {f : ℕ → Bool} {n i : ℕ} (h : every f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact h.1
    exact ih h.2 lt

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma table_ok : every (fun i => test (i+66)) 1374 = true := by decide +kernel

lemma supermart (v : ℕ) (hv : 66 ≤ v) :
    U (branch 0 v) + U (branch 1 v) + (toll v : ℝ)/3 ≤ 2*U v := by
  by_cases h : v < 1440
  · have hh : test v = true := by
      have hh := every_spec table_ok (i := v-66) (by omega)
      rwa [Nat.sub_add_cancel hv] at hh
    simp only [test, decide_eq_true_eq] at hh
    have H : 3*(num (branch 0 v) : ℝ) * den (branch 1 v) * den v +
        3*(num (branch 1 v) : ℝ) * den (branch 0 v) * den v +
        (toll v : ℝ) * den (branch 0 v) * den (branch 1 v) * den v ≤
        6*(num v : ℝ) * den (branch 0 v) * den (branch 1 v) := by exact_mod_cast hh
    unfold U
    have ha := denom (branch 0 v)
    have hb := denom (branch 1 v)
    have hc := denom v
    field_simp
    linarith
  · have uv (a : ℕ) (ha : 720 ≤ a) : U a = 14256 / ((a : ℝ) + 96) := by
      simp only [U, num, den, ite_eq_right (not_lt.mpr ha)]
      push_cast
      rfl
    have hb : 720 ≤ branch 1 v := by simp [branch]; omega
    rw [uv v (by omega), uv _ (by simp [branch]; omega), uv _ hb,
        show toll v = 0 by unfold toll; omega, show branch 0 v = 2*v by rfl]
    push_cast
    have hl : 2*(v : ℝ) ≤ 3*(branch 1 v : ℝ)+39 := by
      exact_mod_cast (show 2*v ≤ 3*branch 1 v + 39 by simp [branch]; omega)
    have hi : (1440:ℝ) ≤ v := by exact_mod_cast le_of_not_gt h
    have ht : (14256:ℝ) / (branch 1 v + 96 : ℝ) ≤ 14256 / (2*(v:ℝ)/3+83) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    refine le_trans (add_le_add_left (add_le_add_right ht _) _) ?_
    field_simp
    nlinarith

lemma z_ge (j i : ℕ) : 66 ≤ z j i := by
  induction j generalizing i with
  | zero => simp [z]
  | succ j ih =>
    have := ih (i/2)
    rw [z]
    unfold cap branch
    split_ifs <;> omega

lemma sum_pairs {α : Type} [AddCommMonoid α] (n : ℕ) (g : ℕ → α) :
    ∑ i ∈ range (2*n), g i = ∑ i ∈ range n, (g (2*i) + g (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, show 2*n+2 = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma pair_z (j i : ℕ) :
    z (j+1) (2*i) = cap j (branch 0 (z j i)) ∧
    z (j+1) (2*i+1) = cap j (branch 1 (z j i)) := by
  simp only [z, show 2*i%2 = 0 by omega, show 2*i/2 = i by omega,
    show (2*i+1)%2 = 1 by omega, show (2*i+1)/2 = i by omega, and_self]

lemma credit_step (j : ℕ) (hj : 15 ≤ j) :
    avg (j+1) (fee j) + avg (j+1) (fun i => U (z (j+1) i)) ≤
      avg j (fun i => U (z j i)) := by
  simp only [avg, ← add_div, ← sum_add_distrib, pow_succ']
  rw [sum_pairs]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : ∀ i, fee j (2*i) + U (z (j+1) (2*i)) +
      (fee j (2*i+1) + U (z (j+1) (2*i+1))) ≤ 2*U (z j i) := by
    intro i
    rw [(pair_z j i).1, (pair_z j i).2]
    simp only [cap, ite_eq_right (not_lt.mpr hj), fee, show 2*i%2 = 0 by omega,
      show (2*i+1)%2 = 1 by omega, show (2*i+1)/2 = i by omega, ite_true,
      ite_eq_right (by decide : (1:ℕ) ≠ 0)]
    linarith [supermart (z j i) (z_ge j i)]
  have h := Finset.sum_le_sum (s := range (2^j)) (fun i _ => he i)
  rw [← mul_sum] at h
  convert mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^j) using 1
  ring

lemma credit_pos (j : ℕ) : 0 ≤ avg j (fun i => U (z j i)) := by
  unfold avg U
  exact div_nonneg (sum_nonneg (fun _ _ => by positivity)) (by positivity)

def tree : ℕ → ℕ → ℕ
  | 0,v => num v * 1000 / den v + 1
  | n+1,v => tree n (min 6144 (branch 0 v)) + tree n (min 6144 (branch 1 v))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma budget : tree 15 66 ≤ 31000 * 2^15 := by decide +kernel

lemma unroll (n j : ℕ) (h : j+n=15) :
    (∑ i ∈ range (2^j), tree n (z j i)) = tree 15 66 := by
  induction j generalizing n with
  | zero =>
    have hn : n=15 := by omega
    simp [hn,z]
  | succ j ih =>
    rw [← ih (n+1) (by omega), pow_succ', sum_pairs]
    apply sum_congr rfl
    intro m _
    rw [(pair_z j m).1, (pair_z j m).2, tree]
    simp only [cap, ite_eq_left (show j < 15 by omega)]

lemma credit_init : avg 15 (fun i => U (z 15 i)) ≤ 31 := by
  have hb (v : ℕ) : U v ≤ (tree 0 v : ℝ) / 1000 := by
    rw [U, div_le_div_iff₀ (denom _) (by norm_num)]
    have he := Nat.mod_add_div (num v * 1000) (den v)
    have hd : 0 < den v := by exact_mod_cast denom v
    have hm := Nat.mod_lt (num v*1000) hd
    exact_mod_cast (show num v * 1000 ≤ tree 0 v * den v by
      rw [tree, Nat.add_mul, one_mul, Nat.mul_comm (_ / _)]; omega)
  have ht := Finset.sum_le_sum (s := range (2^15)) (fun i _ => hb (z 15 i))
  rw [← sum_div, ← Nat.cast_sum, unroll 0 15 (by decide)] at ht
  have bd : (tree 15 66 : ℝ) ≤ 31000 * 2^15 := by exact_mod_cast budget
  unfold avg
  rw [div_le_iff₀ (by positivity)]
  exact ht.trans (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1000)]
                     exact bd.trans (by norm_num))
end HalvingCount

/-! ## Summing charges over dyadic intervals and along a trajectory -/

open Finset
namespace HalvingCount
theorem word_lt (j x : ℕ) : word j x < 2 ^ j := by
  induction j generalizing x with
  | zero => simp [word]
  | succ j ih =>
    rw [word, pow_succ]
    have := ih (T x)
    omega

private theorem next_congr (j x y : ℕ) (h : x%2 = y%2) :
    T x ≡ T y [MOD 2^j] ↔ x ≡ y [MOD 2^(j+1)] := by
  have hh : T x ≡ T y [MOD 2^j] ↔ 2*T x ≡ 2*T y [MOD 2^(j+1)] := by
    rw [pow_succ']
    exact ⟨fun h => h.mul_left' 2, Nat.ModEq.mul_left_cancel' (by decide)⟩
  rw [hh]
  by_cases hx : x % 2 = 0
  · have hy : y % 2 = 0 := h.symm.trans hx
    rw [show 2*T x = x by simp only [T, ite_eq_left hx]; omega,
        show 2*T y = y by simp only [T, ite_eq_left hy]; omega]
  · have hy : y % 2 ≠ 0 := fun hy => hx (h.trans hy)
    rw [show 2*T x = 3*x+1 by simp only [T, ite_eq_right hx]; omega,
        show 2*T y = 3*y+1 by simp only [T, ite_eq_right hy]; omega]
    have hc : (2^(j+1)).Coprime 3 := Nat.Coprime.pow_left _ (by decide)
    exact ⟨fun H => Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) H),
      fun H => (H.mul_left 3).add_right 1⟩

theorem word_eq_iff (j x y : ℕ) : word j x = word j y ↔ x ≡ y [MOD 2^j] := by
  induction j generalizing x y with
  | zero => simp [word, Nat.ModEq, Nat.mod_one]
  | succ j ih =>
    rw [word, word]
    constructor
    · intro h
      have hh : x%2 = y%2 := by omega
      exact (next_congr j x y hh).mp ((ih (T x) (T y)).mp (by omega))
    · intro h
      have hh : x%2 = y%2 := Nat.ModEq.of_dvd (dvd_pow_self _ (by omega)) h
      rw [hh, (ih (T x) (T y)).mpr ((next_congr j x y hh).mpr h)]

theorem word_sum (j : ℕ) (g : ℕ → ℝ) :
    (∑ r ∈ Finset.range (2^j), g (word j r)) = ∑ i ∈ Finset.range (2^j), g i := by
  have h : Set.InjOn (word j) ↑(Finset.range (2^j)) := by
    intro x hx y hy he
    change x ∈ Finset.range (2^j) at hx
    change y ∈ Finset.range (2^j) at hy
    have hh := (word_eq_iff _ _ _).mp he
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hx),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] at hh
  have himg : (Finset.range (2^j)).image (word j) = Finset.range (2^j) :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun x _ => Finset.mem_range.mpr (word_lt j x))
      (Finset.card_image_iff.mpr h).ge
  rw [← Finset.sum_image h, himg]

private theorem split_shell (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ x ∈ Finset.Ico (6*n) (12*n), f x) =
    ∑ r ∈ Finset.range n, ∑ q ∈ Finset.Ico 6 12, f (r+n*q) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun x _ => x.1+n*x.2) (fun x _ => (x%n,x/n)) ?_ ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨r,q⟩ h
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h ⊢
    have hl := Nat.mul_le_mul_right n h.2.1
    have hu := Nat.mul_le_mul_right n h.2.2
    rw [mul_comm n q]
    rw [Nat.succ_mul] at hu
    omega
  · intro x hx
    rw [Finset.mem_Ico] at hx
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hn),
      Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hn).mpr hx.1,
        (Nat.div_lt_iff_lt_mul hn).mpr hx.2⟩⟩
  · rintro ⟨r,q⟩ h
    have hr := Finset.mem_range.mp (Finset.mem_product.mp h).1
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hr, zero_add]
  · intro x _
    exact Nat.mod_add_div x n

private noncomputable def weight (n r q : ℕ) : ℝ :=
  if (r+n*q)%3 ≠ 0 then 1/((r+n*q:ℕ):ℝ) else 0

private theorem wle (n r q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    weight n r q ≤ (1/(q:ℝ)) / n := by
  rw [← div_mul_eq_div_div]
  unfold weight
  split
  · apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) r]
  · positivity

private theorem some_zero (n r q : ℕ) (hc : n%3 ≠ 0) :
    weight n r q = 0 ∨ weight n r (q+1) = 0 ∨ weight n r (q+2) = 0 := by
  have hz : (r+n*q)%3 = 0 ∨ (r+n*(q+1))%3 = 0 ∨ (r+n*(q+2))%3 = 0 := by
    rw [Nat.mul_succ, Nat.mul_add n q 2]
    have hr : (r+n*q)%3<3 := Nat.mod_lt _ (by decide)
    have ht : n%3<3 := Nat.mod_lt _ (by decide)
    rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with h|h <;>
      rcases (show (r+n*q)%3=0 ∨ (r+n*q)%3=1 ∨ (r+n*q)%3=2 by omega) with h'|h'|h' <;>
      rw [← add_assoc, ← add_assoc, Nat.add_mod (r+n*q) n, Nat.add_mod (r+n*q) (n*2),
        Nat.mul_mod n 2, h', h] <;> decide
  rcases hz with h|h|h
  · left; simp [weight, h]
  · right; left; simp [weight, h]
  · right; right; simp [weight, h]

private theorem triple_wle (n r q : ℕ) (hn : 0 < n) (hc : n%3 ≠ 0) (hq : 0 < q) :
    weight n r q + weight n r (q+1) + weight n r (q+2) ≤
      (1/(q:ℝ) + 1/((q:ℝ)+1)) / n := by
  have a := wle n r q hn hq
  have b := wle n r (q+1) hn (by omega)
  have c := wle n r (q+2) hn (by omega)
  push_cast at b c
  have d : 1/((q:ℝ)+2) / n ≤ 1/((q:ℝ)+1) / n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have e : 1/((q:ℝ)+1) / n ≤ 1/(q:ℝ) / n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [add_div]
  rcases some_zero n r q hc with h|h|h <;> linarith

private theorem sum_wle (n r : ℕ) (hn : 0 < n) (hc : n%3 ≠ 0) :
    (∑ q ∈ Finset.Ico 6 12, weight n r q) ≤ (521/1000:ℝ)/n := by
  have h6 := triple_wle n r 6 hn hc (by decide)
  have h9 := triple_wle n r 9 hn hc (by decide)
  norm_num at h6 h9
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ]
  have hh : (13/42:ℝ)/n+(19/90:ℝ)/n ≤ (521/1000:ℝ)/n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- Each parity word has six representatives in this interval.
In each triple one is divisible by 3. The four remaining reciprocal
weights sum to at most (1/6 + 1/7 + 1/9 + 1/10) / 2^j. -/
theorem shell (j : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ x ∈ (Finset.Ico (6*2^j) (12*2^j)).filter (fun x => x%3 ≠ 0), g (word j x) / (x : ℝ)) ≤
      (521/1000:ℝ) * ((∑ i ∈ Finset.range (2^j), g i) / 2^j) := by
  have hc : (2:ℕ)^j%3 ≠ 0 := by
    intro h
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  rw [Finset.sum_filter, split_shell (2^j) (by positivity), ← word_sum j g,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  calc
    _ = g (word j r) * (∑ q ∈ Finset.Ico 6 12, weight (2^j) r q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hw : word j (r+2^j*q) = word j r :=
        (word_eq_iff _ _ _).mpr (Nat.add_mul_mod_self_left r _ q)
      rw [hw]
      unfold weight
      split <;> simp [div_eq_mul_inv]
    _ ≤ g (word j r) * ((521/1000:ℝ)/((2^j:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_wle _ _ (by positivity) hc) (hg _)
    _ = _ := by push_cast; ring

private theorem fee_nonneg (j i : ℕ) : 0 ≤ fee j i := by
  unfold fee
  split <;> positivity

private theorem ch_nonneg (x : ℕ) : 0 ≤ charge x := by
  unfold charge
  split
  · exact le_rfl
  · exact div_nonneg (fee_nonneg _ _) (by positivity)

private theorem ch_layer (j : ℕ) :
    (∑ x ∈ Ico (6*2^(j+1)) (6*2^(j+1+1)), charge x) ≤
      (521/1000:ℝ) * avg (j+1) (fee j) := by
  rw [show (6:ℕ)*2^(j+1+1) = 12*2^(j+1) by ring]
  have h := shell (j+1) (fee j) (fee_nonneg j)
  rw [sum_filter] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have he : level x = j + 1 := by
    refine Nat.log_eq_of_pow_le_of_lt_pow ((Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr ?_)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mpr ?_)
    · rwa [mul_comm]
    · rw [pow_succ 2 (j+1)]
      omega
  by_cases hx : x % 3 = 0 <;> simp only [charge, he, Nat.add_sub_cancel, hx, ne_eq, not_true,
    not_false_eq_true, ite_true, ite_false]

theorem charge_sum (U : ℕ → ℝ)
    (h0 : ∀ j, 0 ≤ avg j (fun i => U (z j i)))
    (h15 : avg 15 (fun i => U (z 15 i)) ≤ 31)
    (hstep : ∀ j, 15 ≤ j → avg (j+1) (fee j) + avg (j+1) (fun i => U (z (j+1) i)) ≤
      avg j (fun i => U (z j i)))
    (s : Finset ℕ) (hs : ∀ x ∈ s, 393216 ≤ x) :
    (∑ x ∈ s, charge x) ≤ 521/1000 * 31 := by
  have hb (j : ℕ) (hj : 15 ≤ j) :
      (∑ x ∈ Ico 393216 (6*2^(j+1)), charge x) +
        521/1000 * avg j (fun i => U (z j i)) ≤ 521/1000 * 31 := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [show (6:ℕ)*2^(15+1) = 393216 by norm_num, Ico_self, sum_empty, zero_add]
      exact mul_le_mul_of_nonneg_left h15 (by norm_num)
    | succ j hj ih =>
      have hlo : 393216 ≤ 6*2^(j+1) := by
        calc
          _ = 6*2^(15+1) := by norm_num
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hj))
      have hhi : 6*2^(j+1) ≤ 6*2^(j+1+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      rw [← sum_Ico_consecutive charge hlo hhi]
      linarith only [ih, hstep j hj, ch_layer j]
  let j := max 15 (s.sup id)
  have hj : 15 ≤ j := le_max_left _ _
  have sub : s ⊆ Ico 393216 (6*2^(j+1)) := by
    intro x hx
    have h : x ≤ j := le_trans (show x ≤ s.sup id from Finset.le_sup (f:=id) hx) (le_max_right _ _)
    have h' : j+1 < 2^(j+1) := Nat.lt_two_pow_self
    exact mem_Ico.mpr ⟨hs x hx, by omega⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub fun x _ _ => ch_nonneg x)
  linarith only [hb j hj, h0 j]

private theorem wmod (j x : ℕ) : word (j+1) x % 2 = x%2 := by
  rw [word]; omega

private theorem wdiv (j x : ℕ) : word (j+1) x / 2 = word j (T x) := by
  rw [word]; omega

private theorem z_bump (j x : ℕ) :
    z j (word j x) ≤ z (j+1) (word (j+1) x) := by
  induction j generalizing x with
  | zero =>
    rw [z, z, z]
    norm_num [cap, branch]
    split <;> omega
  | succ j ih =>
    rw [z, wmod, wdiv, z, wmod, wdiv]
    have h := ih (T x)
    unfold cap branch
    split_ifs <;> omega

theorem z_mono (x : ℕ) {j l : ℕ} (h : j ≤ l) :
    z j (word j x) ≤ z l (word l x) := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact ih.trans (z_bump l x)

private theorem bounded_z (j : ℕ) (hj : 15 ≤ j) (i : ℕ) :
    32 * z j i ≤ 6 * 2^j := by
  induction j, hj using Nat.le_induction generalizing i with
  | base =>
    have h : z 15 i ≤ 6144 := by
      change cap 14 _ ≤ _
      exact min_le_left _ _
    omega
  | succ j hj ih =>
    have h := ih (i/2)
    have hp : (2:ℕ)^15 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
    rw [z, pow_succ]
    unfold cap branch
    split_ifs <;> omega

theorem upper (x : ℕ) (hx : 196608 ≤ x) :
    32 * z (level x) (word (level x) x) ≤ x := by
  have hl : 15 ≤ level x := Nat.le_log_of_pow_le (by decide)
    ((Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr (by omega))
  apply (bounded_z _ hl _).trans
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mp
    (Nat.pow_log_le_self _ (by omega : x/6 ≠ 0))

/-- The multiples of 3 form at most one initial segment. A single
allowance covers the one possible odd departure from that segment. -/
noncomputable def rebate (x : ℕ) := if x % 3 = 0 then (1/1000:ℝ) else 0

lemma point_odd (x y v : ℕ) (hx : 393216 ≤ x) (h : 2*y=3*x+1)
    (hu : 32*v ≤ y) :
    1 / (x : ℝ) + 84/1000 * (branch 1 v : ℝ) / x ≤
    84/1000 * (v : ℝ) / y + 84/1000 * (((toll v : ℝ)/3) / x) := by
  have he : (2:ℝ)*y = 3*x+1 := by exact_mod_cast h
  have ha : (32:ℝ)*v ≤ y := by exact_mod_cast hu
  have hb : (3:ℝ)*branch 1 v + 36 ≤ 2*v + toll v := by
    exact_mod_cast (show 3*branch 1 v + 36 ≤ 2*v + toll v by simp [branch, toll]; omega)
  have xp : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have yp : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb yp.le, congrArg (· * (v:ℝ)) he]

lemma point (x : ℕ) (hx : 393216 ≤ x) :
    ((x % 2 : ℕ) : ℝ) / (x : ℝ) + pot x ≤
      pot (T x) + 84/1000 * charge x + (rebate x - rebate (T x)) := by
  have hj : 16 ≤ level x := Nat.le_log_of_pow_le (by decide)
    ((Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr (by omega))
  obtain ⟨j,hj'⟩ : ∃ j, level x = j+1 := ⟨level x-1,by omega⟩
  have hy : 196608 ≤ T x := by unfold T; split <;> omega
  have hjy : j ≤ level (T x) := by
    have hh := Nat.pow_log_le_self 2 (show x/6 ≠ 0 by omega)
    rw [show Nat.log 2 (x/6) = j+1 from hj', pow_succ] at hh
    apply Nat.le_log_of_pow_le (by decide)
    unfold T
    split <;> omega
  let v := z j (word j (T x))
  have hv : v ≤ z (level (T x)) (word (level (T x)) (T x)) := z_mono _ hjy
  have hu : 32*v ≤ T x := le_trans (Nat.mul_le_mul_left 32 hv) (upper _ hy)
  have hp : (84:ℝ)/1000 * (v:ℝ) / T x ≤ pot (T x) := by
    unfold pot
    gcongr
  rw [pot, charge, hj', z, wmod, wdiv, cap, ite_eq_right (by omega : ¬ j < 15), Nat.add_sub_cancel]
  by_cases hh : x%2 = 0
  · have h2 : (2:ℝ)*T x = x := by
      exact_mod_cast (show 2*T x=x by simp [T,hh]; omega)
    have hr : rebate x = rebate (T x) := by
      simp only [rebate, T, hh, ite_true]
      split_ifs <;> first | rfl | omega
    rw [hh, hr, sub_self, add_zero, fee, wmod, hh]
    simp only [branch, ite_true, Nat.cast_zero, zero_div, zero_add, ite_self,
      Nat.cast_mul, Nat.cast_ofNat, mul_zero, add_zero]
    convert hp using 1
    change 84/1000 * (2*(v:ℝ)) / x = _
    conv_lhs => rhs; rw [← h2]
    ring
  · have ho : x%2=1 := by omega
    have ht : 2*T x = 3*x+1 := by simp [T,hh]; omega
    have hr : rebate (T x) = 0 := ite_eq_right (by omega)
    rw [ho,Nat.cast_one, hr, sub_zero, fee, wmod, ite_eq_right hh, wdiv]
    have hpt := point_odd x (T x) v hx ht hu
    change (1:ℝ) / x + 84/1000 * (branch 1 v : ℝ) / x ≤
        pot (T x) + 84/1000 * (if x%3 = 0 then 0 else (toll v : ℝ)/3/x) + rebate x
    unfold rebate
    split
    · have hq : (toll v : ℝ)/3/x ≤ 1/1000 := by
        have h1 : (393216:ℝ) ≤ x := by exact_mod_cast hx
        have h2 : (toll v : ℝ) ≤ 234 := by exact_mod_cast (show toll v ≤ 234 by unfold toll; omega)
        rw [div_le_iff₀ (by linarith : 0 < (x : ℝ))]
        linarith
      linarith
    · linarith

/-- Along a path with distinct starting points, the charges can be
summed over the set of starts. Only the two endpoint potentials remain. -/
theorem tail (x k : ℕ) (hh : ∀ i < k, 393216 ≤ T^[i] x)
    (hinj : Set.InjOn (fun i => T^[i] x) (Set.Iio k)) :
    (∑ i ∈ range k, ((T^[i] x % 2 : ℕ) : ℝ) / (T^[i] x : ℝ)) ≤ 137/100 := by
  by_cases hk : k = 0
  · subst k; norm_num
  let f : ℕ → ℕ := fun i => T^[i] x
  let q (i : ℕ) := pot (f i) - rebate (f i)
  have hit : ∀ i, f (i+1) = T (f i) := fun i => Function.iterate_succ_apply' ..
  have bound (i : ℕ) (hi : i ∈ range k) :
      ((f i % 2 : ℕ) : ℝ) / (f i : ℝ) ≤
        84/1000 * charge (f i) + (q (i+1) - q i) := by
    have hp := point (f i) (hh i (mem_range.mp hi))
    unfold q
    rw [hit]
    linarith
  have ht := sum_le_sum bound
  rw [sum_add_distrib, ← mul_sum, sum_range_sub] at ht
  have hs := charge_sum U credit_pos credit_init credit_step ((range k).image f) (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hh i (mem_range.mp hi))
  have hf : Set.InjOn f ↑(range k) := by
    intro i hi j hj he
    exact hinj (mem_range.mp hi) (mem_range.mp hj) he
  rw [sum_image hf] at hs
  have hlo : -(1/1000:ℝ) ≤ q 0 := by
    have hp : 0 ≤ pot (f 0) := by unfold pot; positivity
    unfold q rebate
    split <;> linarith
  have hhi : q k ≤ 3/1000 := by
    have hx : 196608 ≤ f k := by
      have ha : 393216 ≤ f (k-1) := hh _ (by omega)
      have hb : f k = T (f (k-1)) := by rw [← hit, Nat.sub_add_cancel (by omega)]
      rw [hb]
      unfold T
      split <;> omega
    have hx' : (0:ℝ) < f k := by exact_mod_cast (show 0 < f k by omega)
    have hu : 32 * (z (level (f k)) (word (level (f k)) (f k)) : ℝ) ≤ f k := by
      exact_mod_cast upper _ hx
    have hp : pot (f k) ≤ 3/1000 := by
      rw [pot, div_le_iff₀ hx']
      linarith
    unfold q rebate
    split <;> linarith
  exact ht.trans (by linarith only [hs,hlo,hhi])

end HalvingCount

/-! ## The finite bound through 393216 -/

namespace HalvingCount
def oddSteps (x : ℕ) : ℕ → ℕ
| 0 => 0
| k+1 => oddSteps (T x) k + x % 2

/- In one high-precision integer, pack many independent lanes in base 2^300.
The x lanes follow the shortcut map until 1. Each corresponding v starts at
126*x, gets tripled at odd steps, then doubles every step after reaching 1.
At time 280 its comparison with 100 * 2^280 is the desired bound.
Room for carries is checked before each step. -/
namespace Packed
def w := 300
def B := 2 ^ w
def H := 2 ^ (w-1)
def G := B / 4 - 1
def K := 280
def D := 100 * 2^K
def fill (a : ℕ) := (a <<< w) - a

/-- The mask u has a single low bit set in each lane. Adding H−2 in each
lane and extracting its top bit tells us whether its current value is ≥ 2. -/
def big (u x : ℕ) := ((x + (H-2)*u) &&& (H*u)) >>> (w-1)
def nxt (u x : ℕ) :=
  let b := big u x
  let o := x &&& b
  ((x + 2*(x &&& fill o) + o + (u-b)) &&& ((B-2)*u)) >>> 1
def nxtV (u x v : ℕ) :=
  let b := big u x
  let o := x &&& b
  v + 2*(v &&& fill o) + (v &&& fill (u-b))

def vec (u x v : ℕ) : ℕ → Bool
| 0 => (x == u) && ((v &&& (G*u)) == v) &&
        (((v + (H-D)*u) &&& (H*u)) == H*u)
| n+1 =>
  ((x &&& (G*u)) == x) && ((v &&& (G*u)) == v) &&
  vec u (nxt u x) (nxtV u x v) n

/-- The base-B digits of u0 are all 1. Those of i0 are 0,1,…,count−1
starting at the least significant digit. -/
def u0 (count : ℕ) := ((1 <<< (w * count))-1)/(B-1)
def i0 (count : ℕ) := (count*(1 <<< (w * count)) - B*u0 count)/(B-1)
def start (x count : ℕ) := x*u0 count + 2*i0 count
def test (x count : ℕ) : Bool :=
  vec (u0 count) (start x count) (126*start x count) K
private lemma bp : 0 < B := by decide +kernel
private lemma hp : 0 < H := by decide +kernel
private lemma gp : G < B := by decide +kernel
private lemma hb : H < B := by decide +kernel
private lemma bp1 : 1 < B := by decide +kernel
private lemma room : 4*G+4 = B := by decide +kernel
private lemma twice : 2*H = B := by decide +kernel
private lemma dl : 2 ≤ D ∧ D < H := by decide +kernel

private lemma split_eq {a b A Z : ℕ} (ha : a < B) (hb : b < B) :
    a + B*A = b + B*Z ↔ a=b ∧ A=Z := by
  constructor
  · intro h
    have d := congrArg (· / B) h
    rw [Nat.add_mul_div_left _ _ bp, Nat.add_mul_div_left _ _ bp,
      Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, zero_add, zero_add] at d
    subst Z
    exact ⟨Nat.add_right_cancel h,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private lemma and_split {a b : ℕ} (A Z : ℕ) (ha : a < B) (hb : b < B) :
    (a + B*A) &&& (b + B*Z) = (a &&& b) + B*(A &&& Z) := by
  have hm : ∀ i j : ℕ, (i &&& j) % B = (i%B &&& j%B) := fun _ _ => Nat.and_mod_two_pow
  have hd : ∀ i j : ℕ, (i &&& j) / B = (i/B &&& j/B) := fun _ _ => Nat.and_div_two_pow
  conv_lhs => rw [← Nat.mod_add_div ((a+B*A) &&& (b+B*Z)) B]
  rw [hm, hd, Nat.add_mul_div_left _ _ bp, Nat.add_mul_div_left _ _ bp,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, zero_add, zero_add,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private lemma shift_split (x X u : ℕ) (hx : x ≤ G) :
    big (1+B*u) (x+B*X) = big 1 x + B*big u X := by
  have h : x+(H-2) < B := by have := room; have := twice; omega
  have d : H ∣ ((x+(H-2)) &&& H) := by
    unfold H
    rw [Nat.and_two_pow]
    exact dvd_mul_left _ _
  unfold big
  rw [show (x+B*X)+(H-2)*(1+B*u) = x+(H-2)+B*(X+(H-2)*u) by ring,
      show H*(1+B*u) = H+B*(H*u) by ring, and_split _ _ h hb, mul_one, mul_one]
  simp only [Nat.shiftRight_eq_div_pow]
  change ((x+(H-2) &&& H) + B*((X+(H-2)*u) &&& (H*u))) / H =
    ((x+(H-2) &&& H)/H) + B*(((X+(H-2)*u) &&& (H*u))/H)
  have e : H ∣ ((X+(H-2)*u) &&& (H*u)) := by
    have me : ∀ i j : ℕ, (i &&& j) % H = (i%H &&& j%H) := fun _ _ => Nat.and_mod_two_pow
    rw [Nat.dvd_iff_mod_eq_zero, me, Nat.mul_mod_right, Nat.and_zero]
  apply (Nat.mul_left_cancel hp)
  rw [Nat.mul_div_cancel' (dvd_add d (dvd_mul_of_dvd_right e B)), mul_add H, Nat.mul_div_cancel' d,
    mul_left_comm H B, Nat.mul_div_cancel' e]

private lemma big_le (u x : ℕ) : big u x ≤ u := by
  unfold big
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.div_le_div_right Nat.and_le_right).trans_eq (Nat.mul_div_cancel_left u hp)

private lemma fill_split {a : ℕ} (A : ℕ) :
    fill (a+B*A) = fill a + B*fill A := by
  have e : ∀ n : ℕ, fill n = (B-1)*n := by
    intro n
    rw [fill,Nat.shiftLeft_eq,mul_comm n, Nat.sub_mul,one_mul]
    rfl
  simp only [e]
  ring

private lemma fill_lt {a : ℕ} (ha : a ≤ 1) : fill a < B := by
  interval_cases a <;> decide +kernel

private lemma high_test {x t : ℕ} (ht : t ≤ H) (hx : x ≤ G) :
    (x + (H-t)) &&& H = if x < t then 0 else H := by
  have sm : x + (H-t) < (1+1)*H := by have := room; have := twice; omega
  have m : (x + (H-t)) &&& H = ((decide ((x+(H-t))/H % 2 = 1)).toNat * H) := by
    unfold H
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  rw [m]
  split
  · rw [Nat.div_eq_of_lt (by omega : x+(H-t)<H)]; simp
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega : 1*H ≤ x+(H-t)) sm,
      show (decide ((1:ℕ)%2=1)).toNat=1 by decide,one_mul]

private lemma big_single {x : ℕ} (hx : x ≤ G) :
    big 1 x = if x < 2 then 0 else 1 := by
  unfold big
  rw [mul_one, mul_one, high_test (dl.1.trans dl.2.le) hx, Nat.shiftRight_eq_div_pow]
  split
  · exact Nat.zero_div _
  · rw [show 2^(w-1) = H from rfl, Nat.div_self hp]

private lemma mask_yes {v : ℕ} (hv : v ≤ G) : v &&& fill 1 = v := by
  have ef : fill 1 = 2^w-1 := by rw [fill,Nat.shiftLeft_eq,one_mul]
  rw [ef, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show v < 2^w from hv.trans_lt gp)]

private lemma last_bit (x : ℕ) : x &&& 1 = x%2 :=
  Nat.and_two_pow_sub_one_eq_mod x 1

def nextX (x : ℕ) := if x=1 then 1 else T x
def nextV (x v : ℕ) := if x=1 then 2*v else if x%2=0 then v else 3*v

private lemma single_step {x v : ℕ} (hx : x ≤ G) (hp : 0 < x) (hv : v ≤ G) :
    x + 2*(x &&& fill (x &&& big 1 x)) + (x &&& big 1 x) + (1-big 1 x) = 2*nextX x ∧
    v + 2*(v &&& fill (x &&& big 1 x)) + (v &&& fill (1-big 1 x)) = nextV x v ∧
    2*nextX x < B ∧ 0 < nextX x ∧ nextV x v < B := by
  have fz : fill 0 = 0 := by decide +kernel
  have ro := room
  unfold nextX nextV T
  rw [big_single hx]
  by_cases he : x=1
  · subst x
    simp only [show (1:ℕ)<2 by decide, Nat.and_zero, fz, Nat.sub_zero,mask_yes hv,↓reduceIte,true_and]
    omega
  · simp only [ite_eq_right (show ¬ x<2 by omega), ite_eq_right he, last_bit, Nat.sub_self, fz, Nat.and_zero]
    by_cases h : x%2 = 0
    · simp only [h, ite_true, fz, Nat.and_zero]
      omega
    · simp only [show x%2 = 1 by omega, mask_yes hv, mask_yes hx, ite_eq_right (by decide : ¬ (1:ℕ)=0)]
      omega

private lemma shift_clear {a : ℕ} (ha : 2*a < B) (U X : ℕ) :
    ((2*a + B*X) &&& ((B-2)*(1+B*U))) >>> 1 =
    a+B*((X &&& ((B-2)*U)) >>> 1) := by
  have ro := room
  rw [show (B-2)*(1+B*U) = B-2+B*((B-2)*U) by ring, and_split _ _ ha (by omega)]
  have e : (2*a &&& (B-2))/2 = a := by
    have d : ∀ i j : ℕ, (i &&& j)/2 = i/2 &&& j/2 := fun _ _ => Nat.and_div_two_pow (n:=1)
    rw [d, Nat.mul_div_cancel_left _ (by decide), show (B-2)/2 = 2^(w-1)-1 by decide +kernel,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show a < 2^(w-1) by change a < H; have := twice;omega)]
  have d : 2 ∣ X &&& ((B-2)*U) := by
    have dm : ∀ i j : ℕ, (i &&& j)%2 = i%2 &&& j%2 := fun _ _ => Nat.and_mod_two_pow (n:=1)
    rw [Nat.dvd_iff_mod_eq_zero, dm, Nat.mul_mod, show (B-2)%2 = 0 by decide +kernel, zero_mul,
      Nat.zero_mod,Nat.and_zero]
  simp only [Nat.shiftRight_eq_div_pow,pow_one]
  rw [← Nat.mul_div_cancel' d] -- replace the upper lane by twice its quotient
  rw [mul_left_comm B 2,Nat.add_mul_div_left _ _ (by decide), e,Nat.mul_div_cancel_left _ (by decide)]

/-- The packed update splits into the scalar update of the low lane
and another packed update on all the remaining lanes. -/
private lemma pair_step (u X V : ℕ) {x v : ℕ} (hx : x ≤ G) (hp : 0 < x) (hv : v ≤ G) :
    nxt (1+B*u) (x+B*X) = nextX x + B*nxt u X ∧
    nxtV (1+B*u) (x+B*X) (v+B*V) = nextV x v + B*nxtV u X V := by
  obtain ⟨eqX,eqV,ltX,_⟩ := single_step hx hp hv
  have b := big_le 1 x
  have c := big_le u X
  have e : 1 + B*u - (big 1 x + B*big u X) = 1-big 1 x + B*(u-big u X) := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left B c
    omega
  have o : x &&& big 1 x ≤ 1 := Nat.and_le_right.trans b
  have s : 1-big 1 x ≤ 1 := Nat.sub_le _ _
  have hx' := hx.trans_lt gp
  have hv' := hv.trans_lt gp
  dsimp only [nxt, nxtV]
  rw [shift_split x X u hx, e, and_split _ _ hx' (b.trans_lt bp1),
    fill_split, fill_split, and_split _ _ hx' (fill_lt o), and_split _ _ hv' (fill_lt o),
    and_split _ _ hv' (fill_lt s)]
  constructor
  · rw [← shift_clear ltX u (X + 2*(X &&& fill (X &&& big u X)) +
      (X &&& big u X) + (u-big u X)), ← eqX]
    congr 2
    ring
  · rw [← eqV]
    ring

private lemma guard {u x X : ℕ} (hx : x < B)
    (h : ((x+B*X) &&& (G*(1+B*u))) = (x+B*X)) :
    x ≤ G ∧ (X &&& (G*u)) = X := by
  rw [show G*(1+B*u)=G+B*(G*u) by ring, and_split _ _ hx gp,
    split_eq (Nat.and_le_left.trans_lt hx) hx] at h
  exact ⟨h.1 ▸ (show (x &&& G) ≤ G from Nat.and_le_right), h.2⟩

private lemma checkD {u v V : ℕ} (hv : v ≤ G)
    (h : ((v+B*V+(H-D)*(1+B*u)) &&& (H*(1+B*u))) = H*(1+B*u)) :
    D ≤ v ∧ ((V+(H-D)*u) &&& (H*u)) = H*u := by
  have lt : v+(H-D) < B := by have := room; have := twice; omega
  rw [show H*(1+B*u)=H+B*(H*u) by ring,
      show v+B*V+(H-D)*(1+B*u)=v+(H-D)+B*(V+(H-D)*u) by ring, and_split _ _ lt hb,
      split_eq (Nat.and_le_right.trans_lt hb) hb, high_test dl.2.le hv] at h
  refine ⟨?_,h.2⟩
  have f := h.1
  split at f <;> have := hp <;> omega

/-- The witness records only the steps before freezing. -/
def Good (x v n : ℕ) : Prop := ∃ k : ℕ, T^[k] x = 1 ∧ (x=1 → k=0) ∧
    2^k * D ≤ 2^n * v * 3^(oddSteps x k)

private lemma good_succ {x v n : ℕ} (h : Good (nextX x) (nextV x v) n) :
    Good x v (n+1) := by
  obtain ⟨k, hk, h1, hd⟩ := h
  by_cases he : x=1
  · subst x
    have := h1 (by simp [nextX])
    subst k
    simp only [nextV,↓reduceIte] at hd
    exact ⟨0,rfl,fun _ => rfl,by rw [pow_succ, mul_assoc (2^n) 2 v]; exact hd⟩
  · simp only [nextX, nextV, ite_eq_right he] at hk hd
    refine ⟨k+1, by rw [Function.iterate_succ_apply];exact hk, fun h => (he h).elim, ?_⟩
    rw [pow_succ,pow_succ,oddSteps,pow_add]
    by_cases h : x%2=0
    · rw [ite_eq_left h] at hd
      rw [h,pow_zero,mul_one]
      linarith only [hd]
    · rw [ite_eq_right h] at hd
      rw [show x%2=1 by omega, pow_one]
      linarith only [hd]

/-- A successful check certifies the first input and validates the tail. -/
private lemma peel (u : ℕ) {n x v X V : ℕ} (hx : x < B) (hp : 0 < x) (hv : v < B)
    (h : vec (1+B*u) (x+B*X) (v+B*V) n = true) :
    Good x v n ∧ vec u X V n = true := by
  induction n generalizing x v X V with
  | zero =>
    simp only [vec, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨⟨he,hg⟩,hd⟩ := h
    obtain ⟨rfl,rfl⟩ := (split_eq hx bp1).mp he
    obtain ⟨hg1,hg2⟩ := guard hv hg
    obtain ⟨hd1,hd2⟩ := checkD hg1 hd
    refine ⟨⟨0,rfl,fun _ => rfl,?_⟩, ⟨rfl,hg2⟩,hd2⟩
    simpa only [oddSteps,pow_zero,one_mul,mul_one] using hd1
  | succ n ih =>
    simp only [vec, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨⟨gx,gv⟩,h⟩ := h
    obtain ⟨gx,gX⟩ := guard hx gx
    obtain ⟨gv,gV⟩ := guard hv gv
    obtain ⟨ex,ev⟩ := pair_step u X V gx hp gv
    rw [ex,ev] at h
    obtain ⟨_,_,ltx,pos,ltv⟩ := single_step gx hp gv
    obtain ⟨good,tested⟩ := ih (by omega : nextX x < B) pos ltv h
    exact ⟨good_succ good,⟨gX,gV⟩,tested⟩

private lemma sh (n : ℕ) : 1 <<< (w*n) = B^n := by
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl

private lemma dpos : 0 < B-1 := Nat.sub_pos_of_lt bp1
private lemma bd : B-1+1 = B := Nat.sub_add_cancel bp

private lemma u_eq {n a : ℕ} (h : B^n = (B-1)*a+1) : u0 n = a := by
  rw [u0, sh, h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ dpos]

private lemma i_eq {n a : ℕ} (h : n*B^n = (B-1)*a+B*u0 n) : i0 n = a := by
  rw [i0, sh, h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ dpos]

private lemma u_spec (n : ℕ) : B^n = (B-1)*u0 n+1 := by
  induction n with
  | zero =>
    rw [u_eq (a:=0) (by simp)]
    simp
  | succ n ih =>
    have step : B^(n+1) = (B-1)*(1+B*u0 n)+1 := by
      rw [pow_succ, ih]
      calc
        _ = (B-1)*(B*u0 n)+B := by ring
        _ = _ := by linear_combination -bd
    rw [u_eq step]
    exact step

private lemma u_succ (n : ℕ) : u0 (n+1) = 1 + B*u0 n := by
  apply u_eq
  rw [pow_succ, u_spec n]
  linear_combination -bd

private lemma i_spec (n : ℕ) : n*B^n = (B-1)*i0 n+B*u0 n := by
  induction n with
  | zero =>
    have z := u_eq (n:=0) (a:=0) (by simp)
    rw [i_eq (a:=0) (by rw [z];simp),z]
    simp
  | succ n ih =>
    have step : (n+1)*B^(n+1) = (B-1)*(B*(i0 n+u0 n))+B*u0 (n+1) := by
      rw [pow_succ,u_succ]
      linear_combination B*ih + B*u_spec n
    rw [i_eq step]
    exact step

private lemma start_succ (x n : ℕ) : start x (n+1) = x+B*start (x+2) n := by
  have eq : i0 (n+1) = B*(i0 n+u0 n) := by
    apply i_eq
    rw [pow_succ,u_succ]
    linear_combination B*i_spec n + B*u_spec n
  unfold start
  rw [eq,u_succ]
  ring

private lemma test_bound {n x : ℕ} (h : test x n = true) (hp : 0 < x)
    (hu : x + 2*n ≤ 393217) {j : ℕ} (hj : j < n) :
    ∃ k : ℕ, T^[k] (x+2*j) = 1 ∧ 100*2^k ≤ 126*(x+2*j)*3^oddSteps (x+2*j) k := by
  induction n generalizing x j with
  | zero => omega
  | succ n ih =>
    unfold test at h
    rw [u_succ,start_succ,Nat.mul_add 126 x, mul_left_comm 126 B] at h
    have ub : 126*393217 < B := by decide +kernel
    obtain ⟨good,ht⟩ := peel _ (by omega : x<B) hp (by omega : 126*x<B) h
    cases j with
    | zero =>
      obtain ⟨k,hk,_,hd⟩ := good
      simp only [mul_zero,add_zero]
      refine ⟨k,hk, Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2^K)⟩
      unfold D at hd
      convert hd using 1 <;> ring
    | succ j =>
      rw [show x+2*(j+1) = x+2+2*j by ring]
      exact ih (x:=x+2) ht (by omega) (by omega) (by omega)

set_option maxHeartbeats 0 in
private theorem batches (i : ℕ) (hi : i < 192) : test (1+2048*i) 1024 = true := by
  interval_cases i <;> decide +kernel

theorem finite_odd (x : ℕ) (hp : 0 < x) (hu : x ≤ 393216) (ho : x%2=1) :
    ∃ k : ℕ, T^[k] x = 1 ∧ 100*2^k ≤ 126*x*3^oddSteps x k := by
  let i := x/2048
  let j := x/2%1024
  have hi : i < 192 := by dsimp [i]; omega
  have hj : j < 1024 := Nat.mod_lt _ (by decide)
  have ex : x = 1+2048*i+2*j := by dsimp [i,j]; omega
  rw [ex]
  exact test_bound (batches i hi) (by omega) (by omega) hj

end Packed

/-- A complete finite verification, including the even starts by induction. -/
theorem finite_bound (x : ℕ) (hp : 0 < x) (hu : x ≤ 393216) :
    ∃ k : ℕ, T^[k] x = 1 ∧ 100*2^k ≤ 126*x*3^oddSteps x k := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x%2=1
    · exact Packed.finite_odd x hp hu h
    have e : x%2=0 := by omega
    obtain ⟨k,hk,hb⟩ := ih (x/2) (by omega) (by omega) (by omega)
    have ht : T x = x/2 := by rw [T,ite_eq_left e]
    refine ⟨k+1,by rw [Function.iterate_succ_apply,ht,hk],?_⟩
    rw [oddSteps,e,ht,add_zero,pow_succ]
    calc
      _ ≤ 2*(126*(x/2)*3^oddSteps (x/2) k) := by linarith only [hb]
      _ = _ := by
        rw [← mul_assoc, mul_left_comm 2 126,show 2*(x/2)=x by omega]
end HalvingCount

/-! ## Combining the two bounds -/

namespace HalvingCount
private lemma posT_path {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T
  split <;> omega

private lemma posAt_path {x : ℕ} (hx : 0 < x) (k : ℕ) : 0 < T^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact posT_path ih

lemma oddSteps_concat (x k l : ℕ) :
    oddSteps x (l+k) = oddSteps (T^[k] x) l + oddSteps x k := by
  induction k generalizing x with
  | zero => simp [oddSteps]
  | succ k ih =>
    rw [Nat.add_succ, oddSteps, ih, Function.iterate_succ_apply, oddSteps, add_assoc]

/-- At each odd step the multiplicative error is 1 + 1/(3x). -/
private lemma one_step_exp {x : ℕ} (hx : 0 < x) :
    (2 : ℝ) * (T x : ℝ) ≤
      Real.exp (((x % 2 : ℕ) : ℝ) / (x : ℝ) / 3) * x * 3^(x % 2) := by
  by_cases h : x % 2 = 0
  · have eq : 2 * T x = x := by unfold T; split <;> omega
    simpa [h] using (show (2 : ℝ) * T x ≤ x by exact_mod_cast eq.le)
  have ho : x % 2 = 1 := by omega
  have eq : 2 * T x = 3*x+1 := by unfold T; split <;> omega
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  rw [ho, Nat.cast_one, pow_one]
  calc
    (2 : ℝ) * T x = 3*x+1 := by exact_mod_cast eq
    _ = (1/(x : ℝ)/3 + 1)*x*3 := by field_simp; ring
    _ ≤ _ := by gcongr; exact Real.add_one_le_exp _

private noncomputable def sum_path (x k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, ((T^[i] x % 2 : ℕ) : ℝ) / (T^[i] x : ℝ)

private lemma exp_path {x : ℕ} (hx : 0 < x) (k : ℕ) :
    (2 : ℝ)^k * (T^[k] x : ℝ) ≤ Real.exp (sum_path x k / 3) * x * 3^(oddSteps x k) := by
  induction k generalizing x with
  | zero => simp [sum_path,oddSteps]
  | succ k ih =>
    have hs : sum_path x (k+1) = sum_path (T x) k + ((x % 2 : ℕ) : ℝ) / (x : ℝ) := by
      unfold sum_path
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [hs, add_div, Real.exp_add, oddSteps, pow_add, Function.iterate_succ_apply, pow_succ]
    calc
      _ = 2 * ((2 : ℝ)^k * (T^[k] (T x) : ℝ)) := by ring
      _ ≤ 2 * (Real.exp (sum_path (T x) k / 3) * T x * 3^(oddSteps (T x) k)) :=
        mul_le_mul_of_nonneg_left (ih (posT_path hx)) (by norm_num)
      _ = Real.exp (sum_path (T x) k / 3) * 3^(oddSteps (T x) k) * (2 * T x) := by ring
      _ ≤ Real.exp (sum_path (T x) k / 3) * 3^(oddSteps (T x) k) *
          (Real.exp (((x % 2 : ℕ) : ℝ) / (x : ℝ) / 3) * x * 3^(x % 2)) :=
        mul_le_mul_of_nonneg_left (one_step_exp hx) (by positivity)
      _ = _ := by ring

private lemma exp_cost : Real.exp (137/300) < 100/63 := by
  rw [show (137 : ℝ) / 300 = (100 : ℕ) * ((137 : ℝ) / 30000) by norm_num,
    Real.exp_nat_mul]
  have h := Real.exp_bound_div_one_sub_of_interval (x := 137/30000)
    (by norm_num) (by norm_num)
  exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_nonneg _) h 100) (by norm_num)

/-- Split at the first visit to the finite range. Its existence uses
only the given arrival at 1. Minimality prevents repeats in the prefix. -/
theorem full
    (base : ∀ x : ℕ, 0 < x → x ≤ 393216 →
      ∃ k : ℕ, T^[k] x = 1 ∧ 100 * 2^k ≤ 126 * x * 3^(oddSteps x k))
    (tail : ∀ x k : ℕ, (∀ i < k, 393216 ≤ T^[i] x) →
      Set.InjOn (fun i => T^[i] x) (Set.Iio k) →
      (∑ i ∈ Finset.range k, ((T^[i] x % 2 : ℕ) : ℝ) / (T^[i] x : ℝ)) ≤ 137/100)
    (x : ℕ) (hx : 0 < x) (hh : ∃ t, T^[t] x = 1) :
    ∃ k : ℕ, T^[k] x = 1 ∧ 2^k < 2*x*3^(oddSteps x k) := by
  have ex : ∃ i : ℕ, T^[i] x ≤ 393216 := by
    obtain ⟨t,ht⟩ := hh
    exact ⟨t,by rw [ht]; decide⟩
  let k := Nat.find ex
  have hk : T^[k] x ≤ 393216 := Nat.find_spec ex
  have earlier {i : ℕ} (hi : i < k) : 393216 < T^[i] x := lt_of_not_ge (Nat.find_min ex hi)
  have unique {i j : ℕ} (hij : i < j) (hj : j < k) : T^[i] x ≠ T^[j] x := by
    intro he
    have e : T^[k-j+i] x = T^[k] x := by
      rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
    exact (earlier (i := k-j+i) (by omega)).not_ge (e.symm ▸ hk)
  have inj : Set.InjOn (fun i => T^[i] x) (Set.Iio k) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with l | h | g
    · exact (unique l hj e).elim
    · exact h
    · exact (unique g hi e.symm).elim
  have hs : sum_path x k ≤ 137/100 := tail x k (fun _ hi => (earlier hi).le) inj
  have he : Real.exp (sum_path x k / 3) < 100/63 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_cost
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have ht : 63 * 2^k * T^[k] x < 100 * x * 3^(oddSteps x k) := by
    have hb : (2 : ℝ)^k * (T^[k] x : ℝ) < 100/63 * x * 3^(oddSteps x k) :=
      lt_of_le_of_lt (exp_path hx k) (by gcongr)
    have hc : (63 : ℝ) * 2^k * T^[k] x < 100 * x * 3^(oddSteps x k) := by linarith
    exact_mod_cast hc
  obtain ⟨l,hl,hb⟩ := base _ (posAt_path hx k) hk
  refine ⟨l+k,by rwa [Function.iterate_add_apply],?_⟩
  rw [oddSteps_concat, pow_add, pow_add]
  apply lt_of_mul_lt_mul_left _ (show (0 : ℕ) ≤ 100 by decide)
  calc
    100 * (2^l * 2^k) = 100 * 2^l * 2^k := by ring
    _ ≤ 126 * T^[k] x * 3^(oddSteps (T^[k] x) l) * 2^k := Nat.mul_le_mul_right _ hb
    _ = 63 * 2^k * T^[k] x * (2 * 3^(oddSteps (T^[k] x) l)) := by ring
    _ < 100 * x * 3^(oddSteps x k) * (2 * 3^(oddSteps (T^[k] x) l)) :=
      Nat.mul_lt_mul_of_pos_right ht (by positivity)
    _ = _ := by ring

end HalvingCount

/-! ## Returning to the original map and counts -/

namespace HalvingCount

private lemma raw_halves (x k : ℕ) :
    halvings x (k+1) = halvings (collatz x) k + (if x % 2 = 0 then 1 else 0) := by
  unfold halvings
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [Function.comp_def, Function.iterate_succ_apply, Function.iterate_zero_apply]
  by_cases h : x % 2 = 0 <;> simp [h] <;> rfl

private lemma raw_triples (x k : ℕ) :
    triplings x (k+1) = triplings (collatz x) k + (if x % 2 = 1 then 1 else 0) := by
  unfold triplings
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [Function.comp_def, Function.iterate_succ_apply, Function.iterate_zero_apply]
  by_cases h : x % 2 = 1 <;> simp [h] <;> rfl

/-- A compressed step comprises either one halving or one tripling and one halving. -/
private lemma raw_block (x l : ℕ) :
    collatz^[1 + x%2] x = T x ∧
    halvings x (l + (1 + x%2)) = halvings (T x) l + 1 ∧
    triplings x (l + (1 + x%2)) = triplings (T x) l + x%2 := by
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with e | e
  · have c : collatz x = T x := by simp [T, collatz, e]
    rw [e, Nat.add_zero, raw_halves, raw_triples]
    simp [e,c]
  have c : collatz (collatz x) = T x := by
    have h : (3*x+1)%2 = 0 := by omega
    simp [T,collatz,e,h]
  have h : (collatz x)%2 = 0 := by unfold collatz; split <;> omega
  rw [e, ← Nat.add_assoc l, raw_halves, raw_triples, raw_halves, raw_triples]
  refine ⟨c,?_⟩
  simp [e,h,c]

private lemma raw_minimal (x K : ℕ) (hk : collatz^[K] x = 1)
    (hm : ∀ j < K, collatz^[j] x ≠ 1) :
    T^[halvings x K] x = 1 ∧ oddSteps x (halvings x K) = triplings x K ∧
    ∀ z, T^[z] x = 1 → halvings x K ≤ z := by
  induction K using Nat.strong_induction_on generalizing x with
  | h K ih =>
    by_cases h0 : K = 0
    · subst K
      exact ⟨hk,rfl,fun _ _ => Nat.zero_le _⟩
    have h1 : x ≠ 1 := hm 0 (by omega)
    have hb : 1 + x%2 ≤ K := by
      by_contra h
      have : K = 1 := by omega
      subst K
      change collatz x = 1 at hk
      unfold collatz at hk
      split at hk <;> omega
    obtain ⟨l,rfl⟩ : ∃ l, K = l + (1+x%2) := ⟨K-(1+x%2),by omega⟩
    obtain ⟨ht,hh,ho⟩ := raw_block x l
    rw [Function.iterate_add_apply,ht] at hk
    have hm' (j : ℕ) (hj : j < l) : collatz^[j] (T x) ≠ 1 := by
      rw [← ht, ← Function.iterate_add_apply]
      exact hm _ (by omega)
    obtain ⟨h,he,minimal⟩ := ih l (by omega) (T x) hk hm'
    rw [hh,ho,Function.iterate_succ_apply,oddSteps,he]
    refine ⟨h,rfl,?_⟩
    rintro (_|z) hz
    · exact (h1 hz).elim
    · rw [Function.iterate_succ_apply] at hz
      exact Nat.succ_le_succ (minimal z hz)

private lemma lower_path (x k : ℕ) :
    x * 3^(oddSteps x k) ≤ 2^k * T^[k] x := by
  induction k generalizing x with
  | zero => simp [oddSteps]
  | succ k ih =>
    have step : x * 3^(x%2) ≤ 2 * T x := by
      unfold T
      split
      · next h => rw [h,pow_zero]; omega
      · rw [show x % 2 = 1 by omega,pow_one]; omega
    rw [oddSteps,pow_add,pow_succ,Function.iterate_succ_apply]
    calc
      _ = (x * 3^(x%2)) * 3^(oddSteps (T x) k) := by ring
      _ ≤ (2 * T x) * 3^(oddSteps (T x) k) := Nat.mul_le_mul_right _ step
      _ = 2 * (T x * 3^(oddSteps (T x) k)) := by ring
      _ ≤ 2 * (2^k * T^[k] (T x)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ring

/-- A bound for any arrival at 1 holds at the first one too. -/
private lemma earlier_arrival {x h k : ℕ} (hh : T^[h] x = 1) (hk : T^[k] x = 1)
    (hle : h ≤ k) (hub : 2^k < 2*x*3^(oddSteps x k)) :
    2^h < 2*x*3^(oddSteps x h) := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+h := ⟨k-h,by omega⟩
  rw [Function.iterate_add_apply,hh] at hk
  have hlo := lower_path 1 l
  rw [hk,mul_one,one_mul] at hlo
  rw [oddSteps_concat, hh, pow_add, pow_add] at hub
  apply Nat.lt_of_mul_lt_mul_left (a := 3^(oddSteps 1 l))
  calc
    _ ≤ 2^l * 2^h := Nat.mul_le_mul_right _ hlo
    _ < 2*x*(3^(oddSteps 1 l) * 3^(oddSteps x h)) := hub
    _ = _ := by ring

theorem bridge
    (hb : ∀ x : ℕ, 0 < x → (∃ t, T^[t] x = 1) →
      ∃ k : ℕ, T^[k] x = 1 ∧ 2^k < 2*x*3^(oddSteps x k))
    (x K : ℕ) (hx : 0 < x) (hk : collatz^[K] x = 1)
    (hm : ∀ j < K, collatz^[j] x ≠ 1) :
    halvings x K = Nat.clog 2 (x * 3 ^ triplings x K) := by
  obtain ⟨hh,ht,hle⟩ := raw_minimal x K hk hm
  obtain ⟨k,hk',hub⟩ := hb x hx ⟨_,hh⟩
  have up := earlier_arrival hh hk' (hle k hk') hub
  have lo := lower_path x (halvings x K)
  rw [hh,mul_one,ht] at lo
  rw [ht, Nat.mul_assoc] at up
  apply Nat.le_antisymm _ (Nat.clog_le_of_le_pow lo)
  by_contra! h
  have hle' := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [pow_succ'] at hle'
  exact up.not_ge (le_trans (Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)) hle')

end HalvingCount


namespace HalvingCount

/-- All positive starts reaching one for the first time at step K. -/
theorem first_hit (x K : ℕ) (hx : 0 < x)
    (hk : collatz^[K] x = 1) (hm : ∀ j < K, collatz^[j] x ≠ 1) :
    halvings x K = Nat.clog 2 (x * 3 ^ triplings x K) :=
  bridge (full finite_bound tail) x K hx hk hm

/-- OEIS A166549 specializes the formula to odd starts. -/
theorem a166549 : ∀ n K : ℕ, 1 ≤ n →
    collatz^[K] (2 * n - 1) = 1 → (∀ j < K, collatz^[j] (2 * n - 1) ≠ 1) →
      halvings (2 * n - 1) K = Nat.clog 2 ((2 * n - 1) * 3 ^ triplings (2 * n - 1) K) := by
  intro n K hn hk hm
  exact first_hit (2*n-1) K (by omega) hk hm

end HalvingCount
