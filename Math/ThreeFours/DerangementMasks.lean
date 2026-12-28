import Math.Shared.Derangements

/-! A coordinate of a derangement sieve records the possible values of
`(-1)^m D(m)` modulo `q`. This uses the same sign in every coordinate,
and the sign cancels the one introduced by shifting the index by `q`. -/

set_option autoImplicit false

namespace ThreeFours.DerangementMasks
open Nat
local notation "D" => numDerangements

def orient {q : ℕ} (m : ℕ) (x : ZMod q) : ZMod q :=
  if m%2=0 then x else -x

private theorem orient_eq {q : ℕ} (m : ℕ) (x : ZMod q) : orient m x = (-1)^m*x := by
  by_cases ev : m%2=0
  · rw [orient,ite_eq_left ev,(even_iff.mpr ev).neg_one_pow,one_mul]
  have od : Odd m := odd_iff.mpr (by omega)
  rw [orient,ite_eq_right ev,od.neg_one_pow,neg_one_mul]

/-- The oriented sequence has period `q` even for odd `q`. -/
theorem period (q b k : ℕ) (hb : q ∣ b) :
    orient (b+k) (D (b+k) : ZMod q) = orient k (D k : ZMod q) := by
  have square : ((-1 : ZMod q)^b)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
  rw [orient_eq,orient_eq,der_shift _ _ _ hb,pow_add,mul_mul_mul_comm,← sq,square,one_mul]

/-- One complete period per modulus. Each bit marks an attainable residue. -/
def masks (qs : List ℕ) : List (ℕ × ℕ) := qs.map fun q =>
  (q, (List.range q).foldl (fun w i =>
    w ||| (1 <<< (orient i (derMod q i : ZMod q)).val)) 0)

def allowed {M : ℕ} (ms : List (ℕ × ℕ)) (x : ZMod M) : Bool :=
  ms.all fun a => a.2.testBit (x.val % a.1)

theorem project {M q mask : ℕ} [NeZero M] [NeZero q] (div : q ∣ M)
    (table : ∀ i : Fin q, mask.testBit (orient i.val (derMod q i.val : ZMod q)).val = true)
    (m : ℕ) : mask.testBit ((orient m (D m : ZMod M)).val % q) = true := by
  have eq : ((orient m (D m : ZMod M)).val : ZMod q) = orient m (D m : ZMod q) := by
    have e := congrArg (ZMod.castHom div (ZMod q)) (ZMod.natCast_zmod_val (orient m (D m : ZMod M)))
    rw [map_natCast] at e
    unfold orient at *
    split_ifs at * <;> simpa only [map_natCast,map_neg] using e
  have h := period q (q*(m/q)) (m%q) (dvd_mul_right _ _)
  rw [Nat.add_comm,Nat.mod_add_div,← derMod_correct q (m%q) (NeZero.pos _)] at h
  rw [← ZMod.val_natCast,eq,h]
  exact table ⟨m%q,Nat.mod_lt _ (NeZero.pos _)⟩

/-- Only coverage of each period is required. The table constructor is
outside the proof and each application can check its own computed masks. -/
theorem image {M : ℕ} {ms : List (ℕ × ℕ)} (pos : M ≠ 0)
    (covers : ∀ a ∈ ms, a.1 ≠ 0 ∧ a.1 ∣ M ∧ ∀ i : Fin a.1,
      a.2.testBit (orient i.val (derMod a.1 i.val : ZMod a.1)).val = true)
    (m : ℕ) : allowed ms (orient m (D m : ZMod M)) = true := by
  let : NeZero M := ⟨pos⟩
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨n,d,e⟩ := covers _ ha
  let : NeZero a.1 := ⟨n⟩
  exact project d e m

end ThreeFours.DerangementMasks
