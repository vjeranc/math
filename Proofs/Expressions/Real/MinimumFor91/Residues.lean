import Proofs.Expressions.Real.MinimumFor91.Cost

namespace ThreeFours.NinetyOne.Residues
open Nat QDomain QDomain.Checks QDomain.Depth
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

/-! Each finite set of targets starts at 91 and is closed under squaring.
The initial guess may have any length. Its closure is proved in the kernel. -/
def targets91 (ps : List ℕ) := close (fun x => x*x%ps.prod) 128 [91]

def Valid (c : Chart) : Prop :=
  c.Closed ∧ 91 ∈ c.ts ∧ ∀ t ∈ c.ts, t*t%c.M ∈ c.ts

instance (c : Chart) : Decidable (Valid c) := by unfold Valid; infer_instance

theorem Valid.hit {c : Chart} (a : Valid c) (k : ℕ) :
    ∃ t ∈ c.ts, Rep ((91:ℚ)^(2^k:ℕ)) (t:ZMod c.M) := by
  induction k with
  | zero => exact ⟨91,a.2.1,by simpa using Rep.nat (M:=c.M) 91⟩
  | succ k ih =>
    obtain ⟨t,mt,ht⟩ := ih
    refine ⟨_,a.2.2 _ mt,?_⟩
    rw [pow_succ (2:ℕ),pow_mul,sq,ZMod.natCast_mod,Nat.cast_mul]
    exact ht.mul ht

theorem translate91 {c : Chart} (ok : Valid c) {test : ZMod c.M → Prop}
    (cover : ∀ t ∈ c.ts, ∀ z ∈ c.mag, test ((t:ZMod c.M)+z) ∧ test ((t:ZMod c.M)-z))
    (k : ℕ) {Z B : ℚ} (hz : Atom Z)
    (cut : |B| = |(91:ℚ)^(2^k:ℕ) + Z|) :
    ∃ b, test b ∧ (Rep B b ∨ Rep B (-b)) := by
  obtain ⟨t,mt,ht⟩ := ok.hit k
  obtain ⟨z,mz,hz'⟩ := ok.1.digit hz
  obtain ⟨a,ha,e⟩ : ∃ a : ZMod c.M, Rep ((91:ℚ)^(2^k:ℕ) + Z) a ∧ test a := by
    rcases abs_choice Z with u|u
    · rw [u] at hz'
      exact ⟨_,ht.add hz',(cover _ mt _ mz).1⟩
    · rw [u] at hz'
      have v := hz'.neg
      rw [neg_neg] at v
      exact ⟨_,ht.add v,by rw [← sub_eq_add_neg]; exact (cover _ mt _ mz).2⟩
  rcases abs_eq_abs.mp cut with rfl|rfl
  · exact ⟨_,e,.inl ha⟩
  exact ⟨_,e,.inr ha.neg⟩

theorem square_grid {c : Chart} (ok : Valid c) {test : ZMod c.M → Prop}
    (flip : ∀ a, test a → test (-a))
    (cover : ∀ t ∈ c.ts, ∀ z ∈ c.mag,
      Fibre test ((t:ZMod c.M)+z) ∧ Fibre test ((t:ZMod c.M)-z))
    (k s : ℕ) {Z B : ℚ} (hz : Atom Z)
    (cut : |B| = |(91:ℚ)^(2^k:ℕ) + Z|) :
    ∃ b, Rep B b ∧ test (b^(2^s:ℕ)) := by
  obtain ⟨a,e,ha|ha⟩ := translate91 ok (test:=Fibre test) cover k hz cut
  · exact ⟨a,ha,e.all s⟩
  refine ⟨-a,ha,?_⟩
  rcases Nat.even_or_odd (2^s) with f|f
  · rw [f.neg_pow]; exact e.all _
  rw [f.neg_pow]; exact flip _ (e.all _)


theorem translate_eq {x y : ℚ} (w : Atom x) {k : ℕ} (h : |x+y| = (91:ℚ)^(2^k:ℕ)) :
    ∃ z, Atom z ∧ |y| = |(91:ℚ)^(2^k:ℕ) + z| := by
  rcases abs_choice (x+y) with f|f
  · exact ⟨-x,w.neg,by rw [← h,f]; ring_nf⟩
  · exact ⟨x,w,by rw [← h,f]; ring_nf; simp⟩

end ThreeFours.NinetyOne.Residues
