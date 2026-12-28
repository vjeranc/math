import Proofs.Expressions.Real.MinimumFor91.Scale

namespace ThreeFours.NinetyOne.Low
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

-- Short modular exponentiation for checks whose exponents reach 65520.
def fast (a : V) : ℕ → ℕ → V
  | 0, _ => 1
  | j+1, k =>
    let b := fast a j (k/2)
    if k%2=0 then b*b else b*b*a

theorem fast_eq (a : V) {j n : ℕ} (h : n < 2^j) : fast a j n = a^n := by
  induction j generalizing n with
  | zero => rw [fast,show n = 0 by simpa using h,pow_zero]
  | succ j ih =>
    rw [pow_succ] at h
    rw [fast,ih (n:=n/2) (by omega),← pow_add]
    split_ifs with e
    · congr 1; omega
    · rw [← pow_succ]; congr 1; omega

def factors : List ℕ := [8,9,5,7,13]
def ix : Chart := ⟨factors,eval% edges factors,[],0,0,0⟩
def exps := ix.ns
def reps := 0 :: exps.map (32760+·)
def bases := mag ++ zi

theorem exp_residue {n : ℕ} (h : Writes 1 n) : n%32760 ∈ exps := by
  have check : ix.parts.Pairwise Coprime ∧ ix.M ∣ (265:ℕ).factorial ∧
      (∀ q ∈ ix.parts, 0 < period q ∧ Even (period q) ∧ q ∣ period q ∧ period q ∣ ix.M) ∧
      (∀ n ∈ seeds, n%ix.M ∈ ix.ns) ∧
      (∀ t ∈ ix.states, t.2 ∈ ix.ns ∧ ∀ q ∈ ix.parts, advance q t.1 = t.2%q) := by
    decide +kernel
  obtain ⟨co,f,pr,ini,step⟩ := check
  have cl : ∀ a ∈ ix.ns, ∀ b : ℕ, b ≡ a [MOD ix.M] →
      ∃ i ∈ ix.ns, numDerangements b ≡ i [MOD ix.M] := by
    intro a ha b hb
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hz',eq⟩ := step z hz
    refine ⟨z.2,hz',(modEq_list_prod_iff co).mpr fun i => ?_⟩
    have l := ix.parts.get_mem i
    obtain ⟨pos,ev,d,d'⟩ := pr _ l
    exact Checks.project hb d d' pos ev (eq _ l)
  obtain ⟨a,ma,e⟩ := Checks.natural f ini cl h
  have lt : ∀ t ∈ ix.ns, t < ix.M := by decide +kernel
  change n%ix.M ∈ ix.ns
  rw [show n%ix.M=a%ix.M from e,mod_eq_of_lt (lt a ma)]
  exact ma

private theorem period_ok : ∀ a ∈ bases, fast a 17 32761 = (a:V) := by decide +kernel
theorem reduce_index {a n : ℕ} (ha : a ∈ bases) (w : Writes 1 n) :
    ∃ k ∈ reps, (a : V)^n = fast a 17 k := by
  by_cases hn : n = 0
  · exact ⟨0,List.mem_cons_self,by rw [fast_eq _ (by decide : 0 < 2^17),hn]⟩
  have p := period_ok a ha
  rw [fast_eq _ (by decide : 32761 < 2^17)] at p
  have loop (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
      (a : V)^(m + 32760*t) = (a : V)^m := by
    induction t with
    | zero => simp
    | succ i ih =>
      rw [show m + 32760*(i+1) = m + 32760*i - 1 + 32761 by omega,pow_add,p,← pow_succ,
        Nat.sub_add_cancel (by omega)]
      exact ih
  refine ⟨32760+n%32760,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,exp_residue w,rfl⟩),?_⟩
  have h := loop n (by omega) 1
  have r := loop (32760+n%32760) (by omega) (n/32760)
  rw [show 32760+n%32760+32760*(n/32760) = n+32760*1 by omega,h] at r
  rwa [fast_eq _ (by norm_num; omega : 32760+n%32760 < 2^17)]

def sqs (x : ℕ) := (List.range 15).map fun i => (sqIter (x:V) i).val
def candidates (t : ℕ) (ys : List ℕ) :=
  ys.flatMap fun x => (sqs x).map fun a => t*a%M

-- Every exponent reduces after a transient of three squarings.
def Word (test : V → Prop) (t x : ℕ) := ∀ i : Fin 15, test ((t:V)*sqIter (x:V) i.val)
instance (test : V → Prop) [DecidablePred test] (t x : ℕ) : Decidable (Word test t x) :=
  by unfold Word; infer_instance

private theorem wrap : ∀ x ∈ zs ++ zi, sqIter (x:V) 15 = sqIter (x:V) 3 := by decide +kernel

theorem Word.all {test : V → Prop} {t x : ℕ} (g : Word test t x) (h : x ∈ zs ++ zi) (s : ℕ) :
    test ((t:V)*(x:V)^(2^s:ℕ)) :=
  Depth.Fibre.all (test := fun v => test ((t:V)*v)) ⟨wrap x h,g⟩ s

end ThreeFours.NinetyOne.Low
